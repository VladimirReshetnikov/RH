import IPRADerivations.Analysis.LinearAlgebra.Local.RationalKernelProductResidue
import IPRADerivations.Analysis.LinearAlgebra.Local.RationalBezoutLinks
import IPRADerivations.Analysis.LinearAlgebra.Local.RationalIdempotentSplit

/-! # Paired kernel generators at an arbitrary positive precision -/

set_option autoImplicit false
set_option maxRecDepth 12000
set_option maxHeartbeats 1900000

namespace LeanProofs.IPRA.Analysis.RationalIntegralRepresentation

open_ipra
open RationalLatticeBox (rectQuotient)
open RationalMatrixTraceAndProjectors (matSub)
open RationalStarAlgebraTraceForm (algMul)

variable {n : ℕ} {Γ : List (Fm PTm n)} {E e d D T S R m k H I J L : PTm n}

theorem kernel_generators (ord : Γ ⊢[PRAAx] orderData E e d D)
    (pair : Γ ⊢[PRAAx] kernelPair E e d T S R m H I J L)
    (hk : Γ ⊢[PRAAx] le one k) :
    let U := pencil E d T m H I
    let C := blend E d S R H I
    let B := pencil E d T m J L
    let t := splitExponent E e d U k
    let Z := powerValue E e d U t
    let W := matSub e Z d one
    let F := rectQuotient k Z (algMul E d Z Z) d one
    let B' := algMul E d B (geometricFactor E e d U t)
    let C' := algMul E d C (powerFactor E e d U t)
    let Y := blend E d Z B' Z W
    let V := blend E d C' W Z W
    Γ ⊢[PRAAx] kernelGenerators E e d T S m k (pencil E d S m Z W) Y (blend E d T R Z W) V
      (blend E d Y V Z W) (algMul E d F (patchError e d B' C')) := by
  have c := ord.andE₁.andE₁
  have base := ord.andE₂.andE₁
  have ie := ord.andE₂.andE₂.andE₁
  have h := bezout_links c base ie pair
  ipra_rcases idempotent_split c.andE₁ base ie h.andE₁.andE₁ hk as ⟨_,_,iz,iw,ip,iq,iF,up,vq,zw⟩
  exact generator_patch ord pair (link_first c base h.andE₁ ip iz up)
    (link_second c base h.andE₂ iq iw vq) iF zw

#print axioms kernel_generators

end LeanProofs.IPRA.Analysis.RationalIntegralRepresentation
