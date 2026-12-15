import IPRADerivations.Algebra.FiniteSeries.QuadraticSubstitution
import IPRADerivations.Algebra.FiniteSeries.EvaluationHom
import IPRADerivations.Algebra.FiniteSeries.TranslatedImage

/-! # Split off the base after a translated quadratic substitution

Start with a bounded relation in dimension D. The new generator
Y satisfies Y² + δ = X, where X is the image of the old generator.
Keeping the even powers and substituting X − δ gives a linear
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

def squarePacket (q D R S δ : PTm n) :=
  squareRelation q D (coeffPower q D R S (basis q D one) D) δ
omit [Coefficients] in
ipra_subst squarePacket [subst_squareRelation,subst_coeffPower,subst_basis]

def squareData (q D R S s δ : PTm n) :=
  let r := squarePacket q D R S δ
  packedEvalData q (two*D) r s (squareParameter q D r s δ) D
omit [Coefficients] in
ipra_subst squareData [subst_packedEvalData,subst_squarePacket,subst_squareParameter]

theorem square_generator [ModularCoefficients] (q D R S s δ : PTm n)
    (hq : Γ ⊢[PRAAx] le two q) (hD : Γ ⊢[PRAAx] le two D) :
    Γ ⊢[PRAAx] inst2 packedEvalBody (basis q D one) (squareData q D R S s δ) ≐
      squareParameter q D (squarePacket q D R S δ) s δ := by
  let J := two*D
  let r := squarePacket q D R S δ
  let X := squareParameter q D r s δ
  have hJ := le_trans Common.one_le_two (doubled_degree D (le_trans Common.one_le_two hD))
  have hr := square_relation_lt q D (coeffPower q D R S (basis q D one) D) δ (le_trans Common.one_le_two hq)
  refine (monic_eval_at q J r s X D _).eqTrans ?_
  refine (monic_eval_basis q J r s X D one hq hJ hr hD).eqTrans ?_
  exact translated_square_power_one q J r s (basis q J one) δ hq hJ hr

theorem square_split_linear [ModularCoefficients] [CoordinateCoefficients] [MonicCoefficients] (q D R S s δ : PTm n)
    (hq : Γ ⊢[PRAAx] le two q) (hD : Γ ⊢[PRAAx] le two D)
    (hR : Γ ⊢[PRAAx] lt R (pw q D)) :
    let r := squarePacket q D R S δ
    let x := squareData q D R S s δ
    let y := translatedData q D R S δ
    Γ ⊢[PRAAx] splitCoeffMap packedEvalBody evenRetraction q D R S (two*D) r s x y ⋏
      coeffLinear packedEvalBody evenRetraction q D R S (two*D) r s x y := by
  intro r x y
  have pos := le_trans Common.one_le_two hq
  have dim := le_trans Common.one_le_two hD
  have hr := square_relation_lt q D (coeffPower q D R S (basis q D one) D) δ pos
  have hom := monic_eval_hom q D R S (two*D) r s (squareParameter q D r s δ)
    hq hD hR (le_trans Common.one_le_two (doubled_degree D dim)) hr
    (square_parameter_power q D (coeffPower q D R S (basis q D one) D) s δ hq dim)
  exact translated_split_linear packedEvalBody q D R S r s δ x hq hD hR hr hom
    (square_generator q D R S s δ hq hD)

#print axioms square_generator
#print axioms square_split_linear

end LeanProofs.IPRA.Algebra.FiniteSeries.MonicCoefficients
