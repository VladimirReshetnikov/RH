import IPRADerivations.Analysis.LinearAlgebra.Local.RationalImageReader

/-! # Reading and recovering scaled integral columns in a rational image -/

set_option autoImplicit false

namespace LeanProofs.IPRA.Analysis.RationalIntegralProjection

open_ipra
open GaussianRationalSyntheticBounds (natCode)
open RationalDivision (rationalEq_refl)
open RationalIntegralBlocks (integerRect integer_mul)
open RationalLocalInversion (scaleMat scaleMat_congr_matEq scaleMat_mul_left)
open RationalMatrixAlgebra

variable {n : ℕ} {Γ : List (Fm PTm n)} {P Y X G M a b m p : PTm n}

theorem image_coordinates (iy : Γ ⊢[PRAAx] integerRect Y m p)
    (eq : Γ ⊢[PRAAx] matEq (matMul G X b a p)
      (scaleMat (natCode M) (matMul P Y b m p) b p) b p) :
    let r := rank P b m
    let Z := matMul (map P b m) Y r m p
    let D := readMap P b m
    Γ ⊢[PRAAx] integerRect Z r p ⋏
      matEq (matMul (matMul D G r b a) X r a p) (scaleMat (natCode M) Z r p) r p ⋏
      matEq (matMul (matMul P (sectionOf P b m) b m r) (matMul (matMul D G r b a) X r a p) b r p)
        (matMul G X b a p) b p := by
  intro r Z D
  have split := selected (Γ := Γ) P b m
  have coords := matEq_trans (matEq_symm (matMul_assoc D P Y r b m p))
    (matMul_congr_left Y r m p (read (Γ := Γ) P b m))
  have scaled := matEq_trans (matMul_assoc D G X r b a p)
    (matEq_trans (matMul_congr_right D r b p eq)
      (matEq_trans (scaleMat_mul_left _ D _ r b p)
        (scaleMat_congr_matEq (rationalEq_refl _) coords)))
  refine .andI (integer_mul split.andE₁ iy) (.andI scaled ?_)
  let B := matMul P (sectionOf P b m) b m r
  have back := matEq_trans (matEq_symm (matMul_assoc B (map P b m) Y b r m p))
    (matMul_congr_left Y b m p split.andE₂.andE₂.andE₂)
  exact matEq_trans (matMul_congr_right B b r p scaled)
    (matEq_trans (scaleMat_mul_left _ B Z b r p)
      (matEq_trans (scaleMat_congr_matEq (rationalEq_refl _) back) (matEq_symm eq)))

#print axioms image_coordinates

end LeanProofs.IPRA.Analysis.RationalIntegralProjection
