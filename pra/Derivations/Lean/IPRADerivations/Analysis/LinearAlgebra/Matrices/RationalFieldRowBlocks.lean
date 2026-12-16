import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalBlockSelector

/-! # A single block row over a rational algebra -/

set_option autoImplicit false

namespace LeanProofs.IPRA.Analysis.RationalBlockRank

open_ipra
open RationalBlockAlgebraDeterminant (isBlockAlgMat subst_isBlockAlgMat)
open RationalBlockMatrices (subMat subst_subMat)

variable {n : ℕ} {Γ : List (Fm PTm n)} {A E a w k h i : PTm n}

theorem row_field (ha : Γ ⊢[PRAAx] isBlockAlgMat E a w k h A) (hi : Γ ⊢[PRAAx] lt i w) :
    Γ ⊢[PRAAx] isBlockAlgMat E a one k h (subMat A (i*h) zero h (k*h)) := by
  have rows := le_congr (succ_eq_add_one i) (.eqRefl w) hi
  have cols := le_congr (zero_add k).eqSymm (.eqRefl _) (le_refl (Γ := Γ) k)
  have slice := slice_in_field ha rows cols
  ipra_rw [zero_mul h,one_mul h] at slice using [subst_isBlockAlgMat,subst_subMat]
  exact slice

#print axioms row_field

end LeanProofs.IPRA.Analysis.RationalBlockRank
