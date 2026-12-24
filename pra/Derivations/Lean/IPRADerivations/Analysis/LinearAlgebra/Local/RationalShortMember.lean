import IPRADerivations.Analysis.LinearAlgebra.Local.RationalShortMultiple
import IPRADerivations.Analysis.LinearAlgebra.Local.RationalLatticeMembership
import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalColumnHeightBounds

/-! # A short nonzero member of an integral lattice

Use the whole index in the short multiple construction. The remaining
multiplier is one, so the short column itself belongs to the lattice. -/

set_option autoImplicit false
set_option maxRecDepth 12000

namespace LeanProofs.IPRA.Analysis.RationalShortMultiple

open_ipra
open RationalColumnHeight (height le_of_entries)
open RationalCosetCode (code_zero_of_product latticeMem)
open RationalIntegralAdjugate (weight subst_weight)
open RationalIntegralBlocks (integerRect)
open RationalLocalInversion (scaleMat_one)
open RationalMatrixAlgebra (matEq_symm matEq_trans)
open RationalOrthogonalBasis (vecZero)

variable {n : ℕ} {Γ : List (Fm PTm n)} {A d : PTm n}

def shortMember (A d : PTm n) := vector A d (weight A d)

ipra_subst shortMember [subst_vector,subst_weight]

theorem short_member (ia : Γ ⊢[PRAAx] integerRect A d d)
    (nz : Γ ⊢[PRAAx] le one (weight A d)) (hd : Γ ⊢[PRAAx] le one d) :
    let X := shortMember A d
    Γ ⊢[PRAAx] integerRect X d one ⋏ neg (vecZero X d) ⋏ latticeMem A d X ⋏
      le (pw (height X d) d) (weight A d) := by
  have s := solution ia hd nz (le_refl one) (Common.mul_one_right _).eqSymm
    (Gcd.gcd_of_dvd (dvd_of_multiple (one_mul _).eqSymm))
  ipra_rcases s as ⟨ix,live,small,bound,iy,eq⟩
  have mem := code_zero_of_product ia nz hd ix iy (matEq_symm (matEq_trans eq (scaleMat_one _ _ _)))
  exact .andI ix (.andI live (.andI mem (le_trans (pw_le_pw d (le_of_entries ix small)) bound)))

#print axioms subst_shortMember
#print axioms short_member

end LeanProofs.IPRA.Analysis.RationalShortMultiple
