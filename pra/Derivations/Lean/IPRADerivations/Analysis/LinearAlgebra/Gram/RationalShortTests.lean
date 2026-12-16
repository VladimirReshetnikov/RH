import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalBorderComplement
import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalMinorPivots
import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalDiscriminantCut
import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalTestTransfer

/-! # Zero term forces a short exceptional test family

The selected pairing minor is nonsingular, so the selected tests
have positive Gram pivots. Their absolute Gram determinant times a
positive square cannot supply a zero term in the full case. -/

set_option autoImplicit false

namespace LeanProofs.IPRA.Analysis.PairedDiscriminants.Cut

open_ipra
open GaussianRationalL1 (scalarAbs)
open GaussianRationalMetric (comparison_to_cleared)
open GaussianRationalSyntheticBounds (natCode natCode_represents)
open RationalAbsoluteProduct (abs_mul)
open RationalArgmin (rationalLE eq_le transitive denominator_positive)
open RationalArithmetic (multiply)
open RationalBlockTriangular (zeroMat)
open RationalBorderMetric (nonzero_of_abs)
open RationalBorderScale (abs_natCode)
open RationalDivision (rationalEq_trans rationalEq_multiply_congr rationalEq_refl)
open RationalExceptionalImage (certificate)
open RationalIntegerNormalization (normalize_preserves_value)
open RationalLocalSmith (nonzero_multiply_iff)
open RationalMatrixAlgebra (matEq)
open RationalMatrixTraceAndProjectors (metricGram metricGram_symmetric)
open RationalMetricPairing (minor_pivots)
open RationalPrimeValuation (nonzero)
open RationalScalarDeterminantGaussianEmbedding (determinant)
open RationalSelectedTests (values testBound)
open RationalSupMetric (denominatorOf)
open RationalSymmetricFactorization (symmetric positivePivots symmetric_positive_nonzero)

variable {n : ℕ} {Γ : List (Fm PTm n)}
variable {H E R b e N f c d : PTm n}

theorem positive_scaled_abs {y : PTm n}
    (hd : Γ ⊢[PRAAx] le one d) (nz : Γ ⊢[PRAAx] nonzero y)
    (eq : Γ ⊢[PRAAx] rationalLE (multiply (natCode d) (scalarAbs y)) (natCode c)) :
    Γ ⊢[PRAAx] le one c := by
  let u := multiply (natCode d) y
  have pos := (nonzero_multiply_iff (natCode d) y).iffMpr
    (.andI (nonzero_of_abs hd (abs_natCode _)) nz)
  have clear := rationalEq_trans (abs_mul (Γ := Γ) (natCode d) y)
    (rationalEq_multiply_congr (abs_natCode d) (rationalEq_refl _))
  have le := comparison_to_cleared _ _ (magnitude u) c (denominatorOf u) one
    (normalize_preserves_value _ _ (denominator_positive u)) (natCode_represents c) (transitive (eq_le clear) eq)
  exact OrderTactics.one_le_of_mul_left (le_trans pos (le_congr (one_mul _) (.eqRefl _) le))

theorem short_of_zero {A q : PTm n}
    (nz : Γ ⊢[PRAAx] nonzero (determinant A q))
    (tests : Γ ⊢[PRAAx] testFamily A q N f c d)
    (hd : Γ ⊢[PRAAx] le one d) (hc : Γ ⊢[PRAAx] c ≐ zero) :
    Γ ⊢[PRAAx] le q (two*f) := by
  unfold testFamily at tests
  ipra_rcases tests as small | full with [nz,hd,hc]
  · exact small.andE₁
  have sq := positive_scaled_abs (pw_one_le hd two) nz full
  have pos := OrderTactics.one_le_of_mul_left (le_congr (.eqRefl _) (Common.pw_two c) sq)
  exact lt_irrefl zero _ (le_congr (.eqRefl _) hc pos)

theorem short_tests (x : Cut n)
    (sh : Γ ⊢[PRAAx] symmetric H b) (ph : Γ ⊢[PRAAx] positivePivots H b)
    (h : Γ ⊢[PRAAx] certificate (values H E x.extra b e x.q) R e x.q)
    (orth : Γ ⊢[PRAAx] matEq (values H E x.common b e x.p) (zeroMat e x.p) e x.p)
    (budget : Γ ⊢[PRAAx] testBound (metricGram H E b e) e x.q N f x.term x.minor)
    (hd : Γ ⊢[PRAAx] le one x.minor) (hc : Γ ⊢[PRAAx] x.term ≐ zero) :
    Γ ⊢[PRAAx] le x.q (two*f) := by
  have data := (RationalSelectedTests.restrict orth budget h).andE₂.andE₂
  have piv := minor_pivots sh ph data.andE₂.andE₁ data.andE₁
  have nz := symmetric_positive_nonzero _ _ (metricGram_symmetric _ _ _ _ sh) piv
  exact short_of_zero nz data.andE₂.andE₂ hd hc

#print axioms short_tests

end LeanProofs.IPRA.Analysis.PairedDiscriminants.Cut
