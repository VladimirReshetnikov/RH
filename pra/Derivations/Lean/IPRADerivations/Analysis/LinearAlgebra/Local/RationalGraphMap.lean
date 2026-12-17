import IPRADerivations.Analysis.LinearAlgebra.Local.RationalGraphIndex
import IPRADerivations.Analysis.LinearAlgebra.Local.RationalLocalInversion

/-! # Clearing rectangular images with one graph basis

A single right change of basis clears W. The same change works after
applying any rectangular map E integral at p, including a map scaled
by a rational multiplier q. Only qE needs to be integral. -/

set_option autoImplicit false

namespace LeanProofs.IPRA.Analysis

open_ipra
open LeanProofs.IPRA.AnalyticNumberTheory.Primes (prime)
open GaussianPolynomialDeterminantTerms (cell)
open RationalArithmetic (multiply)
open RationalDeterminantPrimeIntegral (integral)
open RationalDivision (rationalEq_refl)
open RationalLocalInversion (scaleMat scaleMat_at scaleMat_congr_matEq scaleMat_mul_right
  wellFormedRect_scaleMat)
open RationalMatrixAlgebra

variable {n : ℕ} {Γ : List (Fm PTm n)} {p q E X h L k : PTm n}

/-- Read the weighted entry directly, without a denominator assumption on q. -/
theorem RationalLocalInversion.integral_scale_at {i j : PTm n}
    (hint : Γ ⊢[PRAAx] integralRect p (scaleMat q X h k) h k)
    (hi : Γ ⊢[PRAAx] lt i h) (hj : Γ ⊢[PRAAx] lt j k) :
    Γ ⊢[PRAAx] integral p (multiply q (cell X i j)) :=
  integral_congr (.eqRefl _) (scaleMat_at _ _ _ _ _ _ hi hj) (integralRect_at hint hi hj)

namespace RationalGraphColumns

theorem map_clears (W k : PTm n) (hp : Γ ⊢[PRAAx] prime p)
    (hE : Γ ⊢[PRAAx] integralRect p E h L) :
    Γ ⊢[PRAAx] integralRect p (matMul (matMul E W h L k) (S W L k) h k k) h k :=
  integralRect_congr_matEq _ _ _ _ _ hp (wellFormedRect_matMul _ _ _ _ _)
    (matMul_assoc _ _ _ _ _ _ _) (integralRect_matMul _ _ _ _ _ _ hp hE (clears_at W L k hp))

theorem scaled_map_clears (W k : PTm n) (hp : Γ ⊢[PRAAx] prime p)
    (hE : Γ ⊢[PRAAx] integralRect p (scaleMat q E h L) h L) :
    Γ ⊢[PRAAx] integralRect p
      (scaleMat q (matMul (matMul E W h L k) (S W L k) h k k) h k) h k := by
  refine integralRect_congr_matEq _ _ _ _ _ hp (wellFormedRect_scaleMat _ _ _ _) (matEq_symm ?_)
    (map_clears W k hp hE)
  exact matEq_trans (matMul_congr_left _ _ _ _ (scaleMat_mul_right _ _ _ _ _ _))
    (scaleMat_mul_right _ _ _ _ _ _)

/-- The input columns can be presented by any matrix equal to the image. -/
theorem scaled_map_clears_of_eq {W : PTm n} (hp : Γ ⊢[PRAAx] prime p)
    (hE : Γ ⊢[PRAAx] integralRect p (scaleMat q E h L) h L)
    (eq : Γ ⊢[PRAAx] matEq X (matMul E W h L k) h k) :
    Γ ⊢[PRAAx] integralRect p (scaleMat q (matMul X (S W L k) h k k) h k) h k :=
  integralRect_congr_matEq _ _ _ _ _ hp (wellFormedRect_scaleMat _ _ _ _)
    (scaleMat_congr_matEq (rationalEq_refl _) (matMul_congr_left _ _ _ _ eq))
    (scaled_map_clears W k hp hE)

#print axioms RationalLocalInversion.integral_scale_at
#print axioms scaled_map_clears_of_eq

end RationalGraphColumns
end LeanProofs.IPRA.Analysis
