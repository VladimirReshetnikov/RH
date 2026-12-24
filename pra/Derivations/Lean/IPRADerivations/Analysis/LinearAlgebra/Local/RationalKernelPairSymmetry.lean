import IPRADerivations.Analysis.LinearAlgebra.Local.RationalIdealBezout

/-! # Symmetry of a pair of multiplication congruences

Interchanging the two multipliers exchanges their coefficients in
the Bézout relation. The quotient of their product is unchanged. -/

set_option autoImplicit false
set_option maxRecDepth 12000

namespace LeanProofs.IPRA.Analysis.RationalIntegralRepresentation

open_ipra
open RationalCoupled (algMul_comm)
open RationalIntegralBlocks (integerRect subst_integerRect)
open RationalMatrixAlgebra (matEq subst_matEq matEq_trans)
open RationalMatrixScaling (scaleMat subst_scaleMat)
open RationalMatrixTraceAndProjectors (matAdd_exchange)
open RationalSignedInteger (natCode subst_natCode)
open RationalStarAlgebraTraceForm (isCommRatAlg algMul subst_algMul)

variable {n : ℕ} {Γ : List (Fm PTm n)} {E e d T S R m H I J L : PTm n}

def kernelPair (E e d T S R m H I J L : PTm n) :=
  integerRect T d one ⋏ integerRect S d one ⋏ integerRect R d one ⋏ le one m ⋏
    matEq (algMul E d S T) (scaleMat (natCode m) R d one) d one ⋏
    bezoutFour E e d T S R m H I J L

ipra_subst kernelPair [subst_integerRect,subst_matEq,subst_algMul,subst_scaleMat,
  subst_natCode,subst_bezoutFour]

theorem bezoutFour_swap (bez : Γ ⊢[PRAAx] bezoutFour E e d T S R m H I J L) :
    Γ ⊢[PRAAx] bezoutFour E e d S T R m H J I L := by
  unfold bezoutFour at bez ⊢
  ipra_rcases bez as ⟨ih,ii,ij,il,split⟩
  exact ipra_and [ih,ij,ii,il,matEq_trans (matAdd_exchange _ _ _ _ d one) split]

theorem kernelPair_swap (comm : Γ ⊢[PRAAx] isCommRatAlg E e d)
    (pair : Γ ⊢[PRAAx] kernelPair E e d T S R m H I J L) :
    Γ ⊢[PRAAx] kernelPair E e d S T R m H J I L := by
  unfold kernelPair at pair ⊢
  ipra_rcases pair as ⟨it,is',ir,hm,eq,bez⟩
  exact ipra_and [is',it,ir,hm,matEq_trans (algMul_comm comm T S) eq,bezoutFour_swap bez]

#print axioms subst_kernelPair
#print axioms bezoutFour_swap
#print axioms kernelPair_swap

end LeanProofs.IPRA.Analysis.RationalIntegralRepresentation
