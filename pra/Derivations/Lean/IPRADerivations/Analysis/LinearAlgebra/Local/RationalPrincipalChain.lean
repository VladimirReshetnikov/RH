import IPRADerivations.Analysis.LinearAlgebra.Local.RationalHomothetyPreimage

/-! # Comparing principal ideals across a homothety

A member sent into A generates the same principal ideal as Z
exactly when the original member generates the same principal
ideal as the preimage of Z in B. -/

set_option autoImplicit false
set_option maxRecDepth 12000

namespace LeanProofs.IPRA.Analysis.RationalIntegralRepresentation

open_ipra
open RationalCosetCode (latticeMem)
open RationalIntegralBlocks (integerRect)
open RationalOrthogonalBasis (vecZero)

variable {n : ℕ} {Γ : List (Fm PTm n)} {E e d D A B X Y Z : PTm n}

theorem samePrincipal_symm (h : Γ ⊢[PRAAx] samePrincipal E d X Y) :
    Γ ⊢[PRAAx] samePrincipal E d Y X :=
  .andI h.andE₂ h.andE₁

theorem samePrincipal_trans (ord : Γ ⊢[PRAAx] orderData E e d D)
    (ix : Γ ⊢[PRAAx] integerRect X d one) (lx : Γ ⊢[PRAAx] neg (vecZero X d))
    (iy : Γ ⊢[PRAAx] integerRect Y d one) (ly : Γ ⊢[PRAAx] neg (vecZero Y d))
    (iz : Γ ⊢[PRAAx] integerRect Z d one) (lz : Γ ⊢[PRAAx] neg (vecZero Z d))
    (xy : Γ ⊢[PRAAx] samePrincipal E d X Y) (yz : Γ ⊢[PRAAx] samePrincipal E d Y Z) :
    Γ ⊢[PRAAx] samePrincipal E d X Z := by
  unfold orderData at ord
  ipra_rcases ord as ⟨field,base,_,_,hd⟩
  have alg := field.andE₁.andE₁
  have ny := norm_nonzero field ly
  exact .andI
    (principal_trans alg base ix (norm_nonzero field lx) iy ny iz hd xy.andE₁ yz.andE₁)
    (principal_trans alg base iz (norm_nonzero field lz) iy ny ix hd yz.andE₂ xy.andE₂)

theorem member_compare (ord : Γ ⊢[PRAAx] orderData E e d D)
    (a : Γ ⊢[PRAAx] fullIdeal E A d) (b : Γ ⊢[PRAAx] fullIdeal E B d)
    (hit : Γ ⊢[PRAAx] homothetyBit E e d D A B ≐ one)
    (iy : Γ ⊢[PRAAx] integerRect Y d one) (my : Γ ⊢[PRAAx] latticeMem B d Y)
    (ly : Γ ⊢[PRAAx] neg (vecZero Y d))
    (iz : Γ ⊢[PRAAx] integerRect Z d one) (mz : Γ ⊢[PRAAx] latticeMem A d Z)
    (lz : Γ ⊢[PRAAx] neg (vecZero Z d)) :
    Γ ⊢[PRAAx] Fm.iff (samePrincipal E d (sendMember E e d D A B Y) Z)
      (samePrincipal E d Y (receiveMember E e d D A B Z)) := by
  have h := homothetyBit_spec ord.andE₂.andE₁ ord.andE₂.andE₂.andE₂.andE₂
    a.andE₁ a.andE₂.andE₁ b.andE₁ b.andE₂.andE₁ hit
  ipra_rcases send_member ord a b hit iy my ly as ⟨isend,_,_,_,s⟩
  ipra_rcases receive_member ord a b hit iz mz lz as ⟨irecv,_,live,_,r⟩
  have eq := homothety_principal ord h.andE₂.andE₁ b.andE₂.andE₁ iy isend irecv iz ly live s r
  exact .iffI eq.andE₂ eq.andE₁

#print axioms samePrincipal_symm
#print axioms samePrincipal_trans
#print axioms member_compare

end LeanProofs.IPRA.Analysis.RationalIntegralRepresentation
