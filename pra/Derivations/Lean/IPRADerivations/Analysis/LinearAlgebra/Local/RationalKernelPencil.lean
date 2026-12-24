import IPRADerivations.Analysis.LinearAlgebra.Local.RationalImageTransport
import IPRADerivations.Analysis.LinearAlgebra.Local.RationalKernelLink

/-! # Integral combinations in complementary multiplication kernels

If ST = mR then mX + TY has image m(SX + RY) under S.
Pairing mZ + SW with a solution of SX = mY gives m(XZ + YW). -/

set_option autoImplicit false
set_option maxRecDepth 12000
set_option maxHeartbeats 1800000

namespace LeanProofs.IPRA.Analysis.RationalIntegralRepresentation

open_ipra
open RationalBlockTriangular (matAdd subst_matAdd)
open RationalImageTransport (integer_scale)
open RationalIntegralBlocks (integerBasis integerRect integer_add)
open RationalMatrixAlgebra (matEq)
open RationalMatrixScaling (scaleMat subst_scaleMat)
open RationalSignedInteger (natCode subst_natCode)
open RationalStarAlgebraTraceForm (isCommRatAlg algMul subst_algMul)

variable {n : ℕ} {Γ : List (Fm PTm n)} {E e d T S R m X Y : PTm n}

def pencil (E d T m X Y : PTm n) :=
  matAdd (scaleMat (natCode m) X d one) (algMul E d T Y) d one

ipra_subst pencil [subst_matAdd,subst_scaleMat,subst_natCode,subst_algMul]

theorem pencil_link (c : Γ ⊢[PRAAx] isCommRatAlg E e d)
    (base : Γ ⊢[PRAAx] integerBasis E d)
    (it : Γ ⊢[PRAAx] integerRect T d one) (is' : Γ ⊢[PRAAx] integerRect S d one)
    (ir : Γ ⊢[PRAAx] integerRect R d one)
    (eq : Γ ⊢[PRAAx] matEq (algMul E d S T) (scaleMat (natCode m) R d one) d one)
    (ix : Γ ⊢[PRAAx] integerRect X d one) (iy : Γ ⊢[PRAAx] integerRect Y d one) :
    Γ ⊢[PRAAx] kernelLink E d S m (pencil E d T m X Y) (blend E d S R X Y) := by
  refine .andI (integer_add (integer_scale m ix) (integer_product base it iy))
    (.andI (integer_blend base is' ir ix iy) ?_)
  unfold pencil blend
  ipra_alg_expr c with [eq]
  linear_combination RationalAlgebraQuotient.view c Y * eq

theorem pencil_product (Z W : PTm n) (c : Γ ⊢[PRAAx] isCommRatAlg E e d)
    (h : Γ ⊢[PRAAx] kernelLink E d S m X Y) :
    Γ ⊢[PRAAx] matEq (algMul E d (pencil E d S m Z W) X)
      (scaleMat (natCode m) (blend E d X Y Z W) d one) d one := by
  have eq := h.andE₂.andE₂
  unfold pencil blend
  ipra_alg_expr c with [eq]
  linear_combination RationalAlgebraQuotient.view c W * eq

#print axioms pencil_link
#print axioms pencil_product

end LeanProofs.IPRA.Analysis.RationalIntegralRepresentation
