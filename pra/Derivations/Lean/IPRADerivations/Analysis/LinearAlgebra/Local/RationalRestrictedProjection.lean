import IPRADerivations.Analysis.LinearAlgebra.Local.RationalKernelComplement
import IPRADerivations.Analysis.LinearAlgebra.Local.RationalImageReader

/-! # Restricting a section to the kernel of a split map

The reader factors through E = I − H B. Replacing the section J by E J
keeps its coordinates and puts its columns in the kernel of B. -/

set_option autoImplicit false

namespace LeanProofs.IPRA.Analysis.RationalKernelComplement

open_ipra
open RationalBlockTriangular (matAdd zeroMat matAdd_congr_matEq matMul_zero_left matMul_zero_right)
open RationalIntegralProjection (projection)
open RationalMatrixAlgebra

variable {n : ℕ} {Γ : List (Fm PTm n)}
variable {H B A J L m p q : PTm n}

def kernel (H B J m q p : PTm n) := matMul (complement H B m q) J m m p

ipra_subst kernel [subst_matMul,subst_complement]

theorem restrict
    (bh : Γ ⊢[PRAAx] matEq (matMul B H q m q) (identityMat q) q q)
    (proj : Γ ⊢[PRAAx] projection (complement H B m q) A J m m p)
    (read : Γ ⊢[PRAAx] matEq (matMul L (complement H B m q) p m m) A p m) :
    let K := kernel H B J m q p
    Γ ⊢[PRAAx] matEq (matMul A K p m p) (identityMat p) p p ⋏
      matEq (matMul A H p m q) (zeroMat p q) p q ⋏
      matEq (matMul B K q m p) (zeroMat q p) q p ⋏
      matEq (matAdd (matMul K A m p m) (matMul H B m q m) m m) (identityMat m) m m := by
  let E := complement H B m q
  have ae := matEq_trans (matMul_congr_left E p m m (matEq_symm read))
    (matEq_trans (matMul_assoc L E E p m m m)
      (matEq_trans (matMul_congr_right L p m m (idem bh)) read))
  have ak := matEq_trans (matEq_symm (matMul_assoc A E J p m m p))
    (matEq_trans (matMul_congr_left J p m p ae) proj.andE₂.andE₂.andE₁)
  have ah := matEq_trans (matMul_congr_left H p m q (matEq_symm read))
    (matEq_trans (matMul_assoc L E H p m m q)
      (matEq_trans (matMul_congr_right L p m q (kill_right bh)) (matMul_zero_right p m q L)))
  have bk := matEq_trans (matEq_symm (matMul_assoc B E J q m m p))
    (matEq_trans (matMul_congr_left J q m p (kill_left bh)) (matMul_zero_left q m p J))
  exact .andI ak (.andI ah (.andI bk (matEq_trans
    (matAdd_congr_matEq proj.andE₂.andE₂.andE₂ (matEq_refl _ m m)) (sum H B m q))))

#print axioms restrict

end LeanProofs.IPRA.Analysis.RationalKernelComplement
