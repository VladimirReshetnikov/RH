import IPRADerivations.Algebra.FiniteSeries.MonicShift
import IPRADerivations.Algebra.FiniteSeries.EvenLinear
import IPRADerivations.Algebra.FiniteSeries.EvaluationHom

/-! # A split linear extension of each weighted packet

Evaluate at the shifted square and recover coefficients by keeping
the even powers of the new generator. The projection respects
multiplication by every original coefficient. -/

set_option autoImplicit false
set_option maxHeartbeats 1400000
set_option maxRecDepth 7400

namespace LeanProofs.IPRA.Algebra.FiniteSeries.MonicCoefficients

open_ipra
open Coefficients
open LeanProofs.IPRA.Algebra.FiniteAlgebra.MonicBasis (basis subst_basis)
open LeanProofs.IPRA.Algebra.FiniteAlgebra (doubled_degree)
open LeanProofs.IPRA.Algebra.PolynomialWords (weightedRoot weighted_root_lt)

variable [Coefficients] {n : ℕ} {Γ : List (Fm PTm n)}


def shiftedData (q p D s u : PTm n) :=
  packedEvalData q (two*D) (shiftedRelation q p D u) s (shiftedParameter q p D s u) D
omit [Coefficients] in
ipra_subst shiftedData [subst_packedEvalData,subst_shiftedRelation,subst_shiftedParameter]

variable [ModularCoefficients] [CoordinateCoefficients] [MonicCoefficients]

theorem shifted_hom (q p D S u s : PTm n)
    (hq : Γ ⊢[PRAAx] le two q) (hD : Γ ⊢[PRAAx] le two D) :
    let R := weightedRoot q p u
    let r := shiftedRelation q p D u
    Γ ⊢[PRAAx] coeffHom packedEvalBody q D R S q (two*D) r s (shiftedData q p D s u) := by
  have dim := le_trans Common.one_le_two hD
  have hr := shifted_relation_lt q p D u (le_trans Common.one_le_two hq)
  exact monic_eval_weighted_hom q p D S u (two*D) (shiftedRelation q p D u) s
    (shiftedParameter q p D s u) hq hD (le_trans Common.one_le_two (doubled_degree D dim))
    hr (shifted_parameter_power q p D s u hq dim)

omit [CoordinateCoefficients] [MonicCoefficients] in
theorem shifted_generator (q p D s u : PTm n)
    (hq : Γ ⊢[PRAAx] le two q) (hD : Γ ⊢[PRAAx] le two D) :
    Γ ⊢[PRAAx] inst2 packedEvalBody (basis q D one) (shiftedData q p D s u) ≐
      shiftedParameter q p D s u := by
  let J := two*D
  let r := shiftedRelation q p D u
  let X := shiftedParameter q p D s u
  have hJ := le_trans Common.one_le_two (doubled_degree D (le_trans Common.one_le_two hD))
  have hr := shifted_relation_lt q p D u (le_trans Common.one_le_two hq)
  refine (monic_eval_at q J r s X D _).eqTrans ?_
  refine (monic_eval_basis q J r s X D one hq hJ hr hD).eqTrans ?_
  exact shifted_square_power_one q J r s (basis q J one) hq hJ hr

theorem shifted_split_linear (q p D S u s : PTm n)
    (hq : Γ ⊢[PRAAx] le two q) (hD : Γ ⊢[PRAAx] le two D) :
    let R := weightedRoot q p u
    let r := shiftedRelation q p D u
    let x := shiftedData q p D s u
    let y := evenShiftData q D R S
    Γ ⊢[PRAAx] splitCoeffMap packedEvalBody evenRetraction q D R S (two*D) r s x y ⋏
      coeffLinear packedEvalBody evenRetraction q D R S (two*D) r s x y := by
  intro R r x y
  have pos := le_trans Common.one_le_two hq
  have hR := weighted_root_lt q p D u pos (le_trans Common.one_le_two hD)
  have hr := shifted_relation_lt q p D u pos
  exact even_split_linear packedEvalBody q D R S r s x hq hD hR hr
    (shifted_hom q p D S u s hq hD) (shifted_generator q p D s u hq hD)

#print axioms shifted_hom
#print axioms shifted_generator
#print axioms shifted_split_linear

end LeanProofs.IPRA.Algebra.FiniteSeries.MonicCoefficients
