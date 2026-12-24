import IPRADerivations.Analysis.LinearAlgebra.Local.RationalQuotientInterchange
import IPRADerivations.Analysis.LinearAlgebra.Local.RationalKernelPairSymmetry
import IPRADerivations.Analysis.LinearAlgebra.Local.RationalIdempotentPatch
import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalLatticeRectKey

/-! # Recovering a residue multiple from a partner

Suppose ST = pR and VS = pF. Then RV = TF. Multiplying the
Bézout identity by V now gives V = T(VI + FL) + p(VH + FJ).
In particular only the single test on S is needed. -/

set_option autoImplicit false
set_option maxRecDepth 12000

namespace LeanProofs.IPRA.Analysis.RationalIntegralRepresentation

open_ipra
open RationalMatrixAlgebra (matEq)
open RationalMatrixScaling (scaleMat)
open RationalSignedInteger (natCode)
open RationalStarAlgebraTraceForm (algMul)
open RationalAlgebraQuotient (view)
open RationalCoupled (algMul_comm)
open RationalIntegralBlocks (integerRect)
open RationalLatticeBox (rectKey rectKey_same)
open RationalMatrixAlgebra (matEq_trans)

variable {n : ℕ} {Γ : List (Fm PTm n)} {E e d D p T S R H I J L V F : PTm n}

set_option maxHeartbeats 1600000 in
theorem partner_residue (ord : Γ ⊢[PRAAx] orderData E e d D)
    (pair : Γ ⊢[PRAAx] kernelPair E e d T S R p H I J L)
    (iv : Γ ⊢[PRAAx] integerRect V d one) (iF : Γ ⊢[PRAAx] integerRect F d one)
    (vs : Γ ⊢[PRAAx] matEq (algMul E d V S) (scaleMat (natCode p) F d one) d one) :
    let U := blend E d V F I L
    Γ ⊢[PRAAx] integerRect U d one ⋏
      (rectKey V d one p ≐ rectKey (algMul E d T U) d one p) := by
  have c := ord.andE₁.andE₁
  have b := ord.andE₂.andE₁
  unfold kernelPair bezoutFour at pair
  ipra_rcases pair as ⟨it,_,_,hp,st,ih,ii,ij,il,bez⟩
  have rv := quotient_interchange c hp (matEq_trans (algMul_comm c T S) st) vs
  have iu := integer_blend b iv iF ii il
  refine .andI iu (rectKey_same hp iv (integer_product b it iu) (integer_blend b iv iF ih ij) ?_)
  unfold blend
  ipra_alg_expr c with [bez,vs,rv]
  linear_combination view c J * vs + view c L * rv - view c V * bez

#print axioms partner_residue

end LeanProofs.IPRA.Analysis.RationalIntegralRepresentation
