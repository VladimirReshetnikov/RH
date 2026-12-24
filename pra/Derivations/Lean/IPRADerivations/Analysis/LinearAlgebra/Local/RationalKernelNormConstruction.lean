import IPRADerivations.Analysis.LinearAlgebra.Local.RationalIdempotentSplit
import IPRADerivations.Analysis.LinearAlgebra.Local.RationalKernelLinkPatch

/-! # Producing a norm certificate by a finite power search

Start with two solutions whose opposite endpoints sum to the unit.
Factor the idempotent power through the first endpoint and its
complement through the second, then combine the two solutions. -/

set_option autoImplicit false
set_option maxRecDepth 12000

namespace LeanProofs.IPRA.Analysis.RationalIntegralRepresentation

open_ipra
set_option maxHeartbeats 1800000
open RationalIntegralBlocks (integerBasis integerRect)
open RationalLatticeBox (rectQuotient)
open RationalMatrixAlgebra (matEq)
open RationalMatrixScaling (scaleMat)
open RationalMatrixTraceAndProjectors (matSub)
open RationalSignedInteger (natCode)
open RationalStarAlgebraTraceForm (isCommRatAlg algMul)

variable {n : ℕ} {Γ : List (Fm PTm n)} {E e d T S R m U B C : PTm n}

theorem norm_pair_of_links (c : Γ ⊢[PRAAx] isCommRatAlg E e d)
    (base : Γ ⊢[PRAAx] integerBasis E d) (ie : Γ ⊢[PRAAx] integerRect e d one)
    (it : Γ ⊢[PRAAx] integerRect T d one) (is' : Γ ⊢[PRAAx] integerRect S d one)
    (ir : Γ ⊢[PRAAx] integerRect R d one) (hm : Γ ⊢[PRAAx] le one m)
    (st : Γ ⊢[PRAAx] matEq (algMul E d S T) (scaleMat (natCode m) R d one) d one)
    (h : Γ ⊢[PRAAx] kernelLink E d S m U C)
    (j : Γ ⊢[PRAAx] kernelLink E d S m B (matSub e U d one)) :
    let k := splitExponent E e d U m
    let Z := powerValue E e d U k
    let W := matSub e Z d one
    let F := rectQuotient m Z (algMul E d Z Z) d one
    let B' := algMul E d B (geometricFactor E e d U k)
    let C' := algMul E d C (powerFactor E e d U k)
    let Y := blend E d Z B' Z W
    let V := blend E d C' W Z W
    Γ ⊢[PRAAx] kernelNormPair E e d T S m (pencil E d S m Z W) Y (blend E d T R Z W) V
      (blend E d Y V Z W) (algMul E d F (patchError e d B' C')) := by
  ipra_rcases idempotent_split c.andE₁ base ie h.andE₁ hm as ⟨_,_,iz,iw,ip,iq,iF,up,vq,zw⟩
  exact link_patch c base ie it is' ir st (link_first c base h ip iz up)
    (link_second c base j iq iw vq) iF zw

#print axioms norm_pair_of_links

end LeanProofs.IPRA.Analysis.RationalIntegralRepresentation
