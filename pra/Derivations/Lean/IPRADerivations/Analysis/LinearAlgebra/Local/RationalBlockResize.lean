import IPRADerivations.Analysis.LinearAlgebra.Local.RationalIdealBlock
import IPRADerivations.Analysis.LinearAlgebra.Local.RationalPrincipalChain

/-! # Transporting a row between two cutoffs

Locate the same principal ideal in the new block whenever its size
fits. Uniqueness within the original block recovers the original word
on the return trip. -/

set_option autoImplicit false
set_option maxRecDepth 12000

namespace LeanProofs.IPRA.Analysis.RationalIntegralRepresentation

open_ipra

def resizeWord {n : ℕ} (E e d D A v t k : PTm n) :=
  locate E e d D A t (blockValue e d D A v k)

ipra_subst resizeWord [subst_locate,subst_blockValue]

variable {Γ : List (Fm PTm 1)} {E e d D A v t k : PTm 1}

theorem resize_spec (ord : Γ ⊢[PRAAx] orderData E e d D)
    (a : Γ ⊢[PRAAx] fullIdeal E A d)
    (hk : Γ ⊢[PRAAx] occupied E e d D A v k)
    (small : Γ ⊢[PRAAx] le (blockSize E e d D A v k) t) :
    let l := resizeWord E e d D A v t k
    Γ ⊢[PRAAx] occupied E e d D A t l ⋏
      samePrincipal E d (blockValue e d D A v k) (blockValue e d D A t l) ⋏
      (blockSize E e d D A t l ≐ blockSize E e d D A v k) := by
  ipra_rcases block_spec ord a hk as ⟨ix,mx,lx,_,_⟩
  exact block_find ord a ix mx lx small

theorem resize_inverse (ord : Γ ⊢[PRAAx] orderData E e d D)
    (a : Γ ⊢[PRAAx] fullIdeal E A d)
    (hk : Γ ⊢[PRAAx] occupied E e d D A v k)
    (small : Γ ⊢[PRAAx] le (blockSize E e d D A v k) t) :
    let l := resizeWord E e d D A v t k
    Γ ⊢[PRAAx] resizeWord E e d D A t v l ≐ k := by
  ipra_rcases block_spec ord a hk as ⟨ix,_,lx,_,upper⟩
  ipra_rcases resize_spec ord a hk small as ⟨hl,xy,size⟩
  have back := le_congr size.eqSymm (.eqRefl v) upper
  ipra_rcases resize_spec ord a hl back as ⟨hj,yz,_⟩
  ipra_rcases block_spec ord a hl as ⟨iy,_,ly,_,_⟩
  ipra_rcases block_spec ord a hj as ⟨iz,_,lz,_,_⟩
  exact (block_unique ord a hk hj (samePrincipal_trans ord ix lx iy ly iz lz xy yz)).eqSymm

#print axioms subst_resizeWord
#print axioms resize_spec
#print axioms resize_inverse

end LeanProofs.IPRA.Analysis.RationalIntegralRepresentation
