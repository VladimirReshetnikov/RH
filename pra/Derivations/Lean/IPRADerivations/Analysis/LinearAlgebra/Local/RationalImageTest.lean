import IPRADerivations.Analysis.LinearAlgebra.Local.RationalIntegralProjection

/-! # Enforcing divisibility in the column image

If P H B = P and both B and H are integral, impose the congruences
on B X. Multiplying the quotient by H gives a preimage of the
divided columns under P. Only the width of H enters the index. -/

set_option autoImplicit false

namespace LeanProofs.IPRA.Analysis.RationalIntegralProjection

open_ipra
open GaussianRationalSyntheticBounds (natCode)
open RationalDeterminantPrimeIntegral (integerMatrix)
open RationalIntegralBlocks (integerRect integer_mul)
open RationalLevelBasis (basis quotient)
open RationalLocalInversion (scaleMat scaleMat_mul_left)
open RationalMatrixAlgebra

variable {n : ℕ} {Γ : List (Fm PTm n)}
variable {P H B X S R M b m q p : PTm n}

theorem image_eq
    (project : Γ ⊢[PRAAx] matEq (matMul (matMul P H b m q) B b q m) P b m)
    (eq : Γ ⊢[PRAAx] matEq (matMul (matMul B X q m p) S q p p) (scaleMat (natCode M) R q p) q p) :
    Γ ⊢[PRAAx] matEq (matMul P (matMul X S m p p) b m p)
      (scaleMat (natCode M) (matMul P (matMul H R m q p) b m p) b p) b p := by
  have bx := matEq_trans (matEq_symm (matMul_assoc B X S q m p p)) eq
  refine matEq_trans (matMul_congr_left _ b m p (matEq_symm project)) ?_
  refine matEq_trans (matMul_assoc _ B _ b q m p)
    (matEq_trans (matMul_congr_right _ b q p bx) ?_)
  exact matEq_trans (matMul_assoc P H _ b m q p)
    (matEq_trans (matMul_congr_right _ b m p (scaleMat_mul_left _ H R m q p))
      (scaleMat_mul_left _ P _ b m p))

theorem image_lift (h : Γ ⊢[PRAAx] projection P B H b m q)
    (ix : Γ ⊢[PRAAx] integerRect X m p) (hm : Γ ⊢[PRAAx] le one M) :
    let T := matMul B X q m p
    let S := basis T p q M
    let Y := matMul H (quotient T p q M) m q p
    Γ ⊢[PRAAx] integerRect Y m p ⋏ matEq (matMul P (matMul X S m p p) b m p)
      (scaleMat (natCode M) (matMul P Y b m p) b p) b p := by
  have sol := RationalLevelBasis.spec (integer_mul h.andE₁ ix) hm (le_refl q)
  exact .andI (integer_mul h.andE₂.andE₁ sol.andE₂)
    (image_eq h.andE₂.andE₂.andE₂ sol.andE₁.andE₂.andE₂.andE₂.andE₂.andE₁)

#print axioms image_lift

end LeanProofs.IPRA.Analysis.RationalIntegralProjection
