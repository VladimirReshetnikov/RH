import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalTraceSourceImages
import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalTraceJointProjection

/-! # Remove a common transport from the displacement of two lifts -/

set_option autoImplicit false
set_option maxHeartbeats 850000

namespace LeanProofs.IPRA.Analysis.RationalIntegralPlane

open_ipra
open RationalBlockTriangular (matAdd matNeg_congr_matEq matAdd_congr_matEq zeroMat)
open RationalKernelProduct (cancel_left)
open RationalLocalDefect (matMul_subMat_cols)
open RationalLocalExceptional (matMul_add_right matMul_neg_right)
open RationalLocalLattice (matEq_subMat_zero)
open RationalMatrixAlgebra
open RationalPrimeValuation (nonzero)
open RationalScalarDeterminantGaussianEmbedding (determinant)

variable {n : ℕ} {Γ : List (Fm PTm n)} {T S A B p h r d X Y W L w : PTm n}

theorem extension_standard (A B : PTm n) (dim : Γ ⊢[PRAAx] d ≐ p+h+(r+r)) :
    let S := standardColumns p h r d
    Γ ⊢[PRAAx] matEq (matMul (extendPositive A B p h r) S d d r) S d r := by
  have cols := le_congr (zero_add (Γ := Γ) r).eqSymm (.eqRefl _) (le_add_right r h)
  exact matEq_trans (matMul_neg_right _ _ d d r) (matNeg_congr_matEq
    (matEq_trans (matMul_subMat_cols _ _ d d zero r (r+h) cols)
      (matEq_subMat_zero (le_refl d) (le_add_right r h) (extension_fixes A B dim))))

theorem remove_transport
    (nz : Γ ⊢[PRAAx] nonzero (determinant T d))
    (fixed : Γ ⊢[PRAAx] matEq (matMul T S d d r) S d r)
    (moved : Γ ⊢[PRAAx] matEq (matMul (matMul T Y d d d) B d d w)
      (matAdd (matMul S L d r w) (matMul (matMul T X d d d) W d d w) d w) d w) :
    Γ ⊢[PRAAx] matEq (matMul Y B d d w)
      (matAdd (matMul S L d r w) (matMul X W d d w) d w) d w := by
  have std := matEq_trans (matEq_symm (matMul_assoc T S L d d r w))
    (matMul_congr_left L d r w fixed)
  refine cancel_left nz (matEq_trans (matEq_symm (matMul_assoc T Y B d d d w)) ?_)
  refine matEq_trans moved (matEq_symm (matEq_trans (matMul_add_right T _ _ d d w) ?_))
  exact matAdd_congr_matEq std (matEq_symm (matMul_assoc T X W d d d w))

theorem transported_kernel {F m : PTm n}
    (fixed : Γ ⊢[PRAAx] matEq (matMul F T m d d) F m d)
    (ker : Γ ⊢[PRAAx] matEq (matMul (matMul F X m d d) W m d w) (zeroMat m w) m w) :
    Γ ⊢[PRAAx] matEq (matMul F (matMul (matMul T X d d d) W d d w) m d w)
      (zeroMat m w) m w := by
  have eq := matEq_trans (matEq_symm (matMul_assoc F T X m d d d)) (matMul_congr_left X m d d fixed)
  exact matEq_trans (matEq_symm (matMul_assoc F _ W m d d w))
    (matEq_trans (matMul_congr_left W m d w eq) ker)

#print axioms extension_standard
#print axioms remove_transport
#print axioms transported_kernel

end LeanProofs.IPRA.Analysis.RationalIntegralPlane
