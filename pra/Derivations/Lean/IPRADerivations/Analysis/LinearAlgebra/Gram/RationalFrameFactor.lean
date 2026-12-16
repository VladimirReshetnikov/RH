import IPRADerivations.Analysis.LinearAlgebra.Local.RationalFrameIndex

/-! # Integral coordinates of a square family in an image frame -/

set_option autoImplicit false

namespace LeanProofs.IPRA.Analysis.RationalFrameIndex

open_ipra
open RationalDeterminantPrimeIntegral (integerMatrix)
open RationalIntegralBlocks (integerRect integer_mul subst_integerRect)
open RationalIntegralProjection (rank selected)
open RationalMatrixAlgebra

variable {n : ℕ} {Γ : List (Fm PTm n)}

theorem factor {B Y d u a : PTm n}
    (ib : Γ ⊢[PRAAx] integerRect B d u) (iy : Γ ⊢[PRAAx] integerRect Y u a)
    (size : Γ ⊢[PRAAx] rank B d u ≐ a) :
    let T := matMul (RationalIntegralProjection.map B d u) Y a u a
    Γ ⊢[PRAAx] integerMatrix T a ⋏ matEq (matMul B Y d u a)
      (matMul (basis B d u) (matMul (change B d u) T a a a) d a a) d a := by
  let P := RationalIntegralProjection.map B d u
  have proj := selected (Γ := Γ) B d u
  have ip := proj.andE₁
  have back := (spec ib).andE₂.andE₂.andE₂.andE₁
  have span := matEq_trans (matMul_congr_left P d (rank B d u) u back) proj.andE₂.andE₂.andE₂
  ipra_rw [size] at ip using [subst_integerRect]
  ipra_rw [size] at span using [subst_matEq,subst_matMul]
  refine .andI (integer_mul ip iy) (matEq_trans (matMul_congr_left Y d u a (matEq_symm span)) ?_)
  exact matEq_trans (matMul_assoc _ P Y d a u a)
    (matMul_assoc (basis B d u) (change B d u) _ d a a a)

#print axioms factor

end LeanProofs.IPRA.Analysis.RationalFrameIndex
