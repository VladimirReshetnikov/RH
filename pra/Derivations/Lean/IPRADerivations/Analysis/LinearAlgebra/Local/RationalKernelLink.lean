import IPRADerivations.Analysis.LinearAlgebra.Local.RationalIdempotentPatch

/-! # Linear combinations of integral solutions to SX = mY

The same coefficients combine the inputs X and their quotients Y. -/

set_option autoImplicit false
set_option maxRecDepth 12000

namespace LeanProofs.IPRA.Analysis.RationalIntegralRepresentation

open_ipra
set_option maxHeartbeats 1800000
open RationalBlockTriangular (matAdd)
open RationalIntegralBlocks (integerBasis integerRect subst_integerRect integer_add)
open RationalMatrixAlgebra (matEq subst_matEq)
open RationalMatrixScaling (scaleMat subst_scaleMat)
open RationalSignedInteger (natCode subst_natCode)
open RationalStarAlgebraTraceForm (isCommRatAlg algMul subst_algMul)

variable {n : ℕ} {Γ : List (Fm PTm n)} {E e d S m X Y U V P Z W : PTm n}

def kernelLink (E d S m X Y : PTm n) :=
  integerRect X d one ⋏ integerRect Y d one ⋏
    matEq (algMul E d S X) (scaleMat (natCode m) Y d one) d one

ipra_subst kernelLink [subst_integerRect,subst_matEq,subst_algMul,subst_scaleMat,subst_natCode]

theorem link_mul (c : Γ ⊢[PRAAx] isCommRatAlg E e d)
    (base : Γ ⊢[PRAAx] integerBasis E d)
    (h : Γ ⊢[PRAAx] kernelLink E d S m X Y) (ip : Γ ⊢[PRAAx] integerRect P d one) :
    Γ ⊢[PRAAx] kernelLink E d S m (algMul E d X P) (algMul E d Y P) := by
  refine .andI (integer_product base h.andE₁ ip)
    (.andI (integer_product base h.andE₂.andE₁ ip) ?_)
  have eq := h.andE₂.andE₂
  ipra_alg_expr c with [eq]
  linear_combination RationalAlgebraQuotient.view c P * eq

theorem link_add (c : Γ ⊢[PRAAx] isCommRatAlg E e d)
    (h : Γ ⊢[PRAAx] kernelLink E d S m X Y)
    (k : Γ ⊢[PRAAx] kernelLink E d S m U V) :
    Γ ⊢[PRAAx] kernelLink E d S m (matAdd X U d one) (matAdd Y V d one) := by
  refine .andI (integer_add h.andE₁ k.andE₁)
    (.andI (integer_add h.andE₂.andE₁ k.andE₂.andE₁) ?_)
  have eq := h.andE₂.andE₂
  have eq' := k.andE₂.andE₂
  ipra_alg_expr c with [eq,eq']
  linear_combination eq + eq'

theorem link_blend (c : Γ ⊢[PRAAx] isCommRatAlg E e d)
    (base : Γ ⊢[PRAAx] integerBasis E d)
    (h : Γ ⊢[PRAAx] kernelLink E d S m X Y)
    (k : Γ ⊢[PRAAx] kernelLink E d S m U V)
    (iz : Γ ⊢[PRAAx] integerRect Z d one) (iw : Γ ⊢[PRAAx] integerRect W d one) :
    Γ ⊢[PRAAx] kernelLink E d S m (blend E d X U Z W) (blend E d Y V Z W) :=
  link_add c (link_mul c base h iz) (link_mul c base k iw)

#print axioms subst_kernelLink
#print axioms link_mul
#print axioms link_add
#print axioms link_blend

end LeanProofs.IPRA.Analysis.RationalIntegralRepresentation
