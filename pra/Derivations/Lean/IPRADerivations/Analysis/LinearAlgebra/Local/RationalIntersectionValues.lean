import IPRADerivations.Analysis.LinearAlgebra.Local.RationalImageReader

/-! # Lifting a congruence through an image projection

When the projection fixes the columns of G K, it suffices to impose
the congruence on their coordinates D G K. The section H lifts the quotient. -/

set_option autoImplicit false

namespace LeanProofs.IPRA.Analysis.RationalIntegralProjection

open_ipra
open GaussianRationalSyntheticBounds (natCode)
open RationalDivision (rationalEq_refl)
open RationalLocalInversion (scaleMat scaleMat_congr_matEq scaleMat_mul_left)
open RationalMatrixAlgebra

variable {n : ℕ} {Γ : List (Fm PTm n)}
variable {P H D G K S M R Y b m r a p : PTm n}

theorem intersection
    (fixed : Γ ⊢[PRAAx] matEq
      (matMul (matMul (matMul P H b m r) D b r b) (matMul G K b a p) b b p)
      (matMul G K b a p) b p)
    (eq : Γ ⊢[PRAAx] matEq (matMul (matMul (matMul D G r b a) K r a p) S r p p)
      (scaleMat (natCode M) R r p) r p) :
    Γ ⊢[PRAAx] matEq (matMul G (matMul K S a p p) b a p)
      (scaleMat (natCode M) (matMul P (matMul H R m r p) b m p) b p) b p := by
  let B := matMul P H b m r
  have recover := matEq_trans (matMul_congr_right B b r p (matMul_assoc D G K r b a p))
    (matEq_trans (matEq_symm (matMul_assoc B D _ b r b p)) fixed)
  refine matEq_trans (matEq_symm (matMul_assoc G K S b a p p))
    (matEq_trans (matMul_congr_left S b p p (matEq_symm recover)) ?_)
  exact matEq_trans (matMul_assoc B _ S b r p p)
    (matEq_trans (matMul_congr_right B b r p eq)
      (matEq_trans (scaleMat_mul_left _ B R b r p)
        (scaleMat_congr_matEq (rationalEq_refl _) (matMul_assoc P H R b m r p))))

theorem fixed_of_scaled_image
    (eq : Γ ⊢[PRAAx] matEq K (scaleMat (natCode M) (matMul P Y b m p) b p) b p) :
    let r := rank P b m
    let H := sectionOf P b m
    let D := readMap P b m
    Γ ⊢[PRAAx] matEq (matMul (matMul (matMul P H b m r) D b r b) K b b p) K b p := by
  intro r H D
  let B := matMul P H b m r
  let L := matMul B D b r b
  have proj := matEq_trans (matMul_assoc B D P b r b m)
    (matEq_trans (matMul_congr_right B b r m (read (Γ := Γ) P b m))
      (selected P b m).andE₂.andE₂.andE₂)
  have back := matEq_trans (matEq_symm (matMul_assoc L P Y b b m p))
    (matMul_congr_left Y b m p proj)
  exact matEq_trans (matMul_congr_right L b b p eq)
    (matEq_trans (scaleMat_mul_left _ L _ b b p)
      (matEq_trans (scaleMat_congr_matEq (rationalEq_refl _) back) (matEq_symm eq)))

#print axioms intersection
#print axioms fixed_of_scaled_image

end LeanProofs.IPRA.Analysis.RationalIntegralProjection
