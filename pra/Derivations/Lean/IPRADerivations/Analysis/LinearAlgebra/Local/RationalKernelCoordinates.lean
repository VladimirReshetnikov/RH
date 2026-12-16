import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalPositiveDefiniteInverse
import IPRADerivations.Analysis.LinearAlgebra.Local.RationalLocalDefect

/-! # Coordinates of arbitrary columns in a split kernel

In the invertible stack [U; P], the columns of A have coordinates
[I; 0]. Hence every X killed by P is recovered from U X through A. -/

set_option autoImplicit false

namespace LeanProofs.IPRA.Analysis.RationalKernelProduct

open_ipra
open RationalBlockMatrices (vcatMat)
open RationalBlockTriangular (zeroMat matEq_vcatMat matMul_vcat_left matMul_zero_left)
open RationalLocalDefect (matEq_subMat matEq_subMat_vcat_top)
open RationalMatrixAlgebra
open RationalPositiveDefiniteInverse (ratInv ratInv_mul_left)
open RationalPrimeValuation (nonzero)
open RationalScalarDeterminantGaussianEmbedding (determinant)

variable {n : ℕ} {Γ : List (Fm PTm n)}

theorem cancel_left {G X Y m k : PTm n}
    (nz : Γ ⊢[PRAAx] nonzero (determinant G m))
    (eq : Γ ⊢[PRAAx] matEq (matMul G X m m k) (matMul G Y m m k) m k) :
    Γ ⊢[PRAAx] matEq X Y m k := by
  have undo (Z : PTm n) : Γ ⊢[PRAAx] matEq (matMul (ratInv G m) (matMul G Z m m k) m m k) Z m k :=
    matEq_trans (matEq_symm (matMul_assoc _ G Z m m m k))
      (matEq_trans (matMul_congr_left Z m m k (ratInv_mul_left G m nz)) (matMul_id_left Z m k))
  exact matEq_trans (matEq_symm (undo X))
    (matEq_trans (matMul_congr_right _ m m k eq) (undo Y))

theorem coordinates {U P A X p q k : PTm n}
    (nz : Γ ⊢[PRAAx] nonzero (determinant (vcatMat U P p q (p+q)) (p+q)))
    (ua : Γ ⊢[PRAAx] matEq (matMul U A p (p+q) p) (identityMat p) p p)
    (pa : Γ ⊢[PRAAx] matEq (matMul P A q (p+q) p) (zeroMat q p) q p)
    (px : Γ ⊢[PRAAx] matEq (matMul P X q (p+q) k) (zeroMat q k) q k) :
    Γ ⊢[PRAAx] matEq (matMul A (matMul U X p (p+q) k) (p+q) p k) X (p+q) k := by
  let Z := matMul U X p (p+q) k
  refine cancel_left nz (matEq_trans (matMul_vcat_left U P _ p q (p+q) k)
    (matEq_trans (matEq_vcatMat ?_ ?_) (matEq_symm (matMul_vcat_left U P X p q (p+q) k))))
  · exact matEq_trans (matEq_symm (matMul_assoc U A Z p (p+q) p k))
      (matEq_trans (matMul_congr_left Z p p k ua) (matMul_id_left Z p k))
  exact matEq_trans (matEq_symm (matMul_assoc P A Z q (p+q) p k))
    (matEq_trans (matMul_congr_left Z q p k pa) (matEq_trans (matMul_zero_left q p k Z) (matEq_symm px)))

theorem top_coordinates {S R Z B T p q k : PTm n}
    (eq : Γ ⊢[PRAAx] matEq (matMul (vcatMat S R p q p) Z (p+q) p k)
      (vcatMat B T p q k) (p+q) k) :
    Γ ⊢[PRAAx] matEq (matMul S Z p p k) B p k := by
  have stacked := matEq_trans (matEq_symm (matMul_vcat_left S R Z p q p k)) eq
  have top := matEq_subMat (le_congr (zero_add p).eqSymm (.eqRefl _) (le_add_right p q))
    (le_congr (zero_add k).eqSymm (.eqRefl _) (le_refl k)) stacked
  exact matEq_trans (matEq_symm (matEq_subMat_vcat_top _ _ p q k))
    (matEq_trans top (matEq_subMat_vcat_top B T p q k))

#print axioms coordinates
#print axioms top_coordinates

end LeanProofs.IPRA.Analysis.RationalKernelProduct
