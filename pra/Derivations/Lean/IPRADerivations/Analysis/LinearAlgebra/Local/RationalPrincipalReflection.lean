import IPRADerivations.Analysis.LinearAlgebra.Local.RationalPrincipalRowIndex
import IPRADerivations.Analysis.LinearAlgebra.Local.RationalPrincipalChain

/-! # Equal occupied indices give equal principal ideals

Send the value of the selected word back to the order. This recovers a
generator of the input ideal and depends only on the row index. -/

set_option autoImplicit false
set_option maxRecDepth 12000

namespace LeanProofs.IPRA.Analysis.RationalIntegralRepresentation

open_ipra
open RationalIntegralBlocks (integerRect subst_integerRect)
open RationalMatrixAlgebra (identityMat subst_identityMat)
open RationalOrthogonalBasis (vecZero subst_vecZero)

def principalRead {n : ℕ} (E e d D v r : PTm n) :=
  let I := identityMat d
  let B := classBasis d D (classIndex E e d D I)
  sendMember E e d D I B (blockValue e d D B v (indexWord E e d D v r))

ipra_subst principalRead [subst_sendMember,subst_blockValue,subst_indexWord,subst_classBasis,
  subst_classIndex,subst_identityMat]

variable {Γ : List (Fm PTm 1)} {E e d D v X Y : PTm 1}

theorem principal_read (ord : Γ ⊢[PRAAx] orderData E e d D)
    (ix : Γ ⊢[PRAAx] integerRect X d one) (lx : Γ ⊢[PRAAx] neg (vecZero X d))
    (small : Γ ⊢[PRAAx] le (norm E d X) v) :
    let Z := principalRead E e d D v (principalIndex E e d D v X)
    Γ ⊢[PRAAx] integerRect Z d one ⋏ neg (vecZero Z d) ⋏ samePrincipal E d Z X := by
  have a := order_ideal ord
  ipra_rcases class_list ord a as ⟨_,hj,hit⟩
  have b := (class_entry ord hj).andE₂.andE₁
  ipra_rcases principal_block ord ix lx small as ⟨on,_,same⟩
  have hk := ((classRow_iff _ _ _ _ _ _ _).iffMp on).andE₂
  ipra_rcases block_spec ord b hk as ⟨iw,mw,lw,_,_⟩
  ipra_rcases send_member ord a b hit iw mw lw as ⟨iz,_,lz,_,_⟩
  have back := (member_compare ord a b hit iw mw lw ix (order_member ord ix) lx).iffMpr
    (samePrincipal_symm same)
  have word := (row_index_at ord on).andE₂.andE₂.andE₂
  dsimp only [principalRead,principalIndex]
  ipra_rw [word] using [subst_integerRect,neg,subst_vecZero,subst_samePrincipal,subst_sendMember,
    subst_blockValue]
  exact ipra_and [iz,lz,back]

theorem principal_reflection (ord : Γ ⊢[PRAAx] orderData E e d D)
    (ix : Γ ⊢[PRAAx] integerRect X d one) (lx : Γ ⊢[PRAAx] neg (vecZero X d))
    (sx : Γ ⊢[PRAAx] le (norm E d X) v)
    (iy : Γ ⊢[PRAAx] integerRect Y d one) (ly : Γ ⊢[PRAAx] neg (vecZero Y d))
    (sy : Γ ⊢[PRAAx] le (norm E d Y) v)
    (eq : Γ ⊢[PRAAx] principalIndex E e d D v X ≐ principalIndex E e d D v Y) :
    Γ ⊢[PRAAx] samePrincipal E d X Y := by
  ipra_rcases principal_read ord ix lx sx as ⟨_,_,left⟩
  ipra_rcases principal_read ord iy ly sy as ⟨iz,lz,right⟩
  ipra_rw [eq] at left using [subst_samePrincipal,subst_principalRead]
  exact samePrincipal_trans ord ix lx iz lz iy ly (samePrincipal_symm left) right

#print axioms subst_principalRead
#print axioms principal_read
#print axioms principal_reflection

end LeanProofs.IPRA.Analysis.RationalIntegralRepresentation
