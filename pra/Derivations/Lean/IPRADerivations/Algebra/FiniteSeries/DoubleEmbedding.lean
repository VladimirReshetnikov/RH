import IPRADerivations.Algebra.FiniteSeries.DoubleRelation
import IPRADerivations.Algebra.FiniteSeries.EvaluationHom
import IPRADerivations.Algebra.FiniteSeries.EvenLinear

/-! # A split quadratic extension over any monic packet

Start with a bounded relation in dimension D. The new generator
Y satisfies Y² + 1 = X, where X is the image of the old generator.
Keeping the even powers and substituting X − 1 gives a linear
left inverse on normalized coefficient codes. -/

set_option autoImplicit false
set_option maxHeartbeats 1600000
set_option maxRecDepth 7400

namespace LeanProofs.IPRA.Algebra.FiniteSeries.MonicCoefficients

open_ipra
open Coefficients
open LeanProofs.IPRA.Algebra.FiniteAlgebra.MonicBasis (basis subst_basis)
open LeanProofs.IPRA.Algebra.FiniteAlgebra (doubled_degree)

variable [Coefficients] {n : ℕ} {Γ : List (Fm PTm n)}

def doublePacket (q D R S : PTm n) :=
  doubleRelation q D (coeffPower q D R S (basis q D one) D)
omit [Coefficients] in
ipra_subst doublePacket [subst_doubleRelation,subst_coeffPower,subst_basis]

def doubleData (q D R S s : PTm n) :=
  let r := doublePacket q D R S
  packedEvalData q (two*D) r s (doubleParameter q D r s) D
omit [Coefficients] in
ipra_subst doubleData [subst_packedEvalData,subst_doublePacket,subst_doubleParameter]

theorem double_generator [ModularCoefficients] (q D R S s : PTm n)
    (hq : Γ ⊢[PRAAx] le two q) (hD : Γ ⊢[PRAAx] le two D) :
    Γ ⊢[PRAAx] inst2 packedEvalBody (basis q D one) (doubleData q D R S s) ≐
      doubleParameter q D (doublePacket q D R S) s := by
  let J := two*D
  let r := doublePacket q D R S
  let X := doubleParameter q D r s
  have hJ := le_trans Common.one_le_two (doubled_degree D (le_trans Common.one_le_two hD))
  have hr := double_relation_lt q D (coeffPower q D R S (basis q D one) D) (le_trans Common.one_le_two hq)
  refine (monic_eval_at q J r s X D _).eqTrans ?_
  refine (monic_eval_basis q J r s X D one hq hJ hr hD).eqTrans ?_
  exact shifted_square_power_one q J r s (basis q J one) hq hJ hr

theorem double_split_linear [ModularCoefficients] [CoordinateCoefficients] [MonicCoefficients] (q D R S s : PTm n)
    (hq : Γ ⊢[PRAAx] le two q) (hD : Γ ⊢[PRAAx] le two D)
    (hR : Γ ⊢[PRAAx] lt R (pw q D)) :
    let r := doublePacket q D R S
    let x := doubleData q D R S s
    let y := evenShiftData q D R S
    Γ ⊢[PRAAx] splitCoeffMap packedEvalBody evenRetraction q D R S (two*D) r s x y ⋏
      coeffLinear packedEvalBody evenRetraction q D R S (two*D) r s x y := by
  intro r x y
  have pos := le_trans Common.one_le_two hq
  have dim := le_trans Common.one_le_two hD
  have hr := double_relation_lt q D (coeffPower q D R S (basis q D one) D) pos
  have hom := monic_eval_hom q D R S (two*D) r s (doubleParameter q D r s)
    hq hD hR (le_trans Common.one_le_two (doubled_degree D dim)) hr
    (double_parameter_power q D (coeffPower q D R S (basis q D one) D) s hq dim)
  exact even_split_linear packedEvalBody q D R S r s x hq hD hR hr hom
    (double_generator q D R S s hq hD)

#print axioms double_generator
#print axioms double_split_linear

end LeanProofs.IPRA.Algebra.FiniteSeries.MonicCoefficients
