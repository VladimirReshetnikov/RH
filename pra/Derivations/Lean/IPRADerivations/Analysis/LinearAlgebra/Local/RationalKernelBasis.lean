import IPRADerivations.Analysis.LinearAlgebra.Local.RationalKernelOrder
import IPRADerivations.Analysis.LinearAlgebra.Local.RationalKernelCoordinates
import IPRADerivations.Analysis.LinearAlgebra.Local.RationalIntegralProduct

/-! # Integral coordinates of every solution of a congruence system

For W X = M Y the retraction applied to [X; −Y] recovers integral
coordinates in S. In particular a split restriction with an integral
quotient spans the full kernel, including for rectangular families X. -/

set_option autoImplicit false

namespace LeanProofs.IPRA.Analysis.RationalKernelProduct

open_ipra
open GaussianRationalSyntheticBounds (natCode)
open RationalBlockMatrices (vcatMat subst_vcatMat)
open RationalBlockTriangular (matNeg subst_matNeg)
open RationalIntegralBlocks (integerRect integer_mul integer_vcat integer_neg)
open RationalLocalInversion (scaleMat scaleMat_mul_right)
open RationalMatrixAlgebra

variable {n : ℕ} {Γ : List (Fm PTm n)}
variable {M S p r W R U q X Y k : PTm n}

def read (U X Y p q k : PTm n) :=
  matMul U (vcatMat X (matNeg Y q k) p q k) p (p+q) k

ipra_subst read [subst_matMul,subst_vcatMat,subst_matNeg]

theorem recover (hm : Γ ⊢[PRAAx] le one M)
    (h : Γ ⊢[PRAAx] levelRestriction M S p r W R U q)
    (ix : Γ ⊢[PRAAx] integerRect X p k) (iy : Γ ⊢[PRAAx] integerRect Y q k)
    (eq : Γ ⊢[PRAAx] matEq (matMul W X q p k) (scaleMat (natCode M) Y q k) q k) :
    Γ ⊢[PRAAx] integerRect (read U X Y p q k) p k ⋏
      matEq (matMul S (read U X Y p q k) p p k) X p k := by
  have nz := (regular hm h).andE₁
  unfold levelRestriction at h
  ipra_rcases h as ⟨_,_,_,iu,rows,inv⟩
  have a := annihilate W _ S R p q (matEq_trans rows (matEq_symm (scalar_rows M R p q)))
  have x := annihilate W _ X Y p q (matEq_trans eq (matEq_symm (scalar_rows M Y k q)))
  exact .andI (integer_mul iu (integer_vcat ix (integer_neg iy)))
    (top_coordinates (coordinates nz inv a x))

theorem generate {Z : PTm n}
    (h : Γ ⊢[PRAAx] levelRestriction M S p r W R U q)
    (ir : Γ ⊢[PRAAx] integerRect R q p) (iz : Γ ⊢[PRAAx] integerRect Z p k) :
    Γ ⊢[PRAAx] integerRect (matMul S Z p p k) p k ⋏ integerRect (matMul R Z q p k) q k ⋏
      matEq (matMul W (matMul S Z p p k) q p k)
        (scaleMat (natCode M) (matMul R Z q p k) q k) q k := by
  unfold levelRestriction at h
  ipra_rcases h as ⟨_,is,_,_,rows,_⟩
  exact .andI (integer_mul is iz) (.andI (integer_mul ir iz)
    (matEq_trans (matEq_symm (matMul_assoc W S Z q p p k))
      (matEq_trans (matMul_congr_left Z q p k rows) (scaleMat_mul_right _ R Z q p k))))

#print axioms recover
#print axioms generate

end LeanProofs.IPRA.Analysis.RationalKernelProduct
