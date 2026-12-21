import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalMatrixScalingLaws
import IPRADerivations.Analysis.Polynomials.Products.RationalConstantSegment
import IPRADerivations.Analysis.Polynomials.Products.RationalSplitColumns

/-! # Local weights on a prefix of a stored matrix

The scaled entries need to be integral only on the prefix being read.
The row stride is the full matrix width. -/

set_option autoImplicit false

namespace LeanProofs.IPRA.Analysis.RationalConstantMatrix

open_ipra
open LeanProofs.IPRA.AnalyticNumberTheory.Primes (prime)
open LeanProofs.IPRA.Foundations.SequenceComposition (stores length)
open LeanProofs.IPRA.Foundations.MasterCertificate (entry)
open GaussianPolynomialDeterminantTerms (cell)
open RationalMatrixScaling (scaleMat integral_scale_at)
open RationalMatrixAlgebra (integralRect)
open RationalWeightedLocal (constant coefficients subst_coefficients)
open TableAddress (addresses)

variable {n : ℕ} {Γ : List (Fm PTm n)} {p b B X m r M o l i j : PTm n}

theorem stored_weight (hp : Γ ⊢[PRAAx] prime p) (hm : Γ ⊢[PRAAx] le one m)
    (hl : Γ ⊢[PRAAx] le l r)
    (stored : Γ ⊢[PRAAx] stores M o (segment B X r (pred m)))
    (bound : Γ ⊢[PRAAx] integralRect p (scaleMat b B X l) X l)
    (hi : Γ ⊢[PRAAx] lt i X) (hj : Γ ⊢[PRAAx] lt j l) :
    let a := cell (addresses o X r) i j
    Γ ⊢[PRAAx] lt a (length M) ⋏ coefficients p b (entry M a) m := by
  have read := stored_buffer stored hi (lt_of_lt_of_le hj hl)
  refine .andI read.andE₁ ?_
  have coef := constant (pred m) hp (integral_scale_at bound hi hj)
  ipra_rw [← Common.pos_of_one_le hm] at coef using [subst_coefficients]
  ipra_rw [read.andE₂] using [subst_coefficients]
  exact coef

#print axioms stored_weight

end LeanProofs.IPRA.Analysis.RationalConstantMatrix
