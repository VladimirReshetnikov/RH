import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalTraceSectionPower

/-! # Pay for the additional ambient dimensions with the section pairing -/

set_option autoImplicit false
set_option maxHeartbeats 600000
set_option maxRecDepth 11000

namespace LeanProofs.IPRA.Analysis.RationalMetricGraph

open_ipra
open GaussianRationalSyntheticBounds (natCode_multiply)
open PairedDiscriminants (magnitude)
open RationalAbsoluteProduct (abs_congr abs_mul)
open RationalBlockRank (absolute_power)
open RationalDeterminantPrimeIntegral (integerMatrix determinant_denominator_one)
open RationalDivision (rationalEq_trans rationalEq_symm rationalEq_of_eq rationalEq_multiply_congr)
open RationalOrthogonalBasis (natCode_inj)
open RationalPrimeValuation (nonzero)
open RationalScalarDeterminantGaussianEmbedding (determinant)
open RationalStarAlgebraTraceForm (traceForm determinant_traceForm)
open private abs_integer from IPRADerivations.Analysis.LinearAlgebra.Gram.RationalUnimodularGram

variable {n : ℕ} {Γ : List (Fm PTm n)} {T G u b v h P : PTm n}

theorem trace_magnitude (it : Γ ⊢[PRAAx] integerMatrix T h)
    (ig : Γ ⊢[PRAAx] integerMatrix G (u*h)) :
    Γ ⊢[PRAAx] magnitude (determinant (traceForm T G u h) (u*h)) ≐
      pw (magnitude (determinant T h)) u * magnitude (determinant G (u*h)) := by
  have dt := abs_integer _ (determinant_denominator_one _ _ it)
  have dg := abs_integer _ (determinant_denominator_one _ _ ig)
  have form := abs_integer _ (determinant_denominator_one _ _ (integer_traceForm it ig))
  refine natCode_inj (rationalEq_trans (rationalEq_symm form)
    (rationalEq_trans (abs_congr (determinant_traceForm T G u h)) ?_))
  exact rationalEq_trans (abs_mul _ _) (rationalEq_trans
    (rationalEq_multiply_congr (absolute_power u dt) dg) (rationalEq_of_eq (natCode_multiply _ _)))

/-- A bound using only the projected discriminant forces the contribution
of all extra dimensions to be at most one. -/
theorem uncorrected_limit (it : Γ ⊢[PRAAx] integerMatrix T h)
    (ig : Γ ⊢[PRAAx] integerMatrix G (u*h))
    (dim : Γ ⊢[PRAAx] u ≐ b+v)
    (nz : Γ ⊢[PRAAx] nonzero (determinant (traceForm T G u h) (u*h))) :
    let Δ := magnitude (determinant T h)
    (Γ ⊢[PRAAx] le (magnitude (determinant (traceForm T G u h) (u*h))) (pw Δ b)) →
    (Γ ⊢[PRAAx] le (pw Δ v) one) := by
  intro Δ cap
  let D := magnitude (determinant G (u*h))
  have eq : Γ ⊢[PRAAx] magnitude (determinant (traceForm T G u h) (u*h)) ≐
      pw Δ b * (pw Δ v * D) := by
    refine (trace_magnitude it ig).eqTrans ?_
    change Γ ⊢[PRAAx] pw Δ u * D ≐ _
    ipra_rw [dim,pw_add Δ b v]
    exact mul_assoc _ _ _
  have pos := le_congr (.eqRefl one) (trace_magnitude it ig) nz
  have hd := OrderTactics.one_le_of_mul_right pos
  have hb := le_trans nz cap
  have limit := Common.mul_cancel_le hb (le_congr eq (Common.mul_one_right _).eqSymm cap)
  exact le_trans (le_congr (Common.mul_one_right _) (.eqRefl _)
    (mul_le_mul_left (pw Δ v) hd)) limit

theorem ambient_bound (it : Γ ⊢[PRAAx] integerMatrix T h)
    (ig : Γ ⊢[PRAAx] integerMatrix G (u*h))
    (dim : Γ ⊢[PRAAx] u ≐ b+v) :
    let Δ := magnitude (determinant T h)
    (Γ ⊢[PRAAx] le (magnitude (determinant G (u*h))) (pw Δ v)) →
    (Γ ⊢[PRAAx] le (pw Δ v) P) →
    (Γ ⊢[PRAAx] le (magnitude (determinant (traceForm T G u h) (u*h)))
      (pw Δ b * pw P two)) := by
  intro Δ small gain
  have eq : Γ ⊢[PRAAx] pw Δ u ≐ pw Δ b * pw Δ v := by
    ipra_rw [dim]
    exact pw_add _ _ _
  have bound := mul_le_mul_left (pw Δ b) (Common.mul_le_mul gain (le_trans small gain))
  refine le_congr ?_ (congrMul (.eqRefl _) (Common.pw_two P).eqSymm) bound
  exact ((trace_magnitude it ig).eqTrans
    ((congrMul eq (.eqRefl _)).eqTrans (mul_assoc _ _ _))).eqSymm

#print axioms trace_magnitude
#print axioms uncorrected_limit
#print axioms ambient_bound

end LeanProofs.IPRA.Analysis.RationalMetricGraph
