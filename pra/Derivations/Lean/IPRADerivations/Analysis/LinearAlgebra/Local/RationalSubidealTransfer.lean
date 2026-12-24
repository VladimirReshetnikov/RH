import IPRADerivations.Analysis.LinearAlgebra.Local.RationalHomothetyPreimage
import IPRADerivations.Analysis.LinearAlgebra.Local.RationalSubidealSize

/-! # The member map for an inclusion of full ideals

For B homothetic to A inside C, the two coordinate maps between B
and A are inverse on nonzero members. Viewing the image in C
multiplies the relative size by the index of A in C. -/

set_option autoImplicit false
set_option maxRecDepth 12000

namespace LeanProofs.IPRA.Analysis.RationalIntegralRepresentation

open_ipra
open RationalCosetCode (latticeMem columnsIn)
open RationalIntegralBlocks (integerRect)
open RationalKernelProduct (cancel_left)
open RationalLevelBasis (cancel_scale)
open RationalMatrixAlgebra (matEq matEq_trans matEq_symm)
open RationalOrthogonalBasis (vecZero)

variable {n : ℕ} {Γ : List (Fm PTm n)} {E e d D A B C Y Z : PTm n}

theorem send_receive (ord : Γ ⊢[PRAAx] orderData E e d D)
    (a : Γ ⊢[PRAAx] fullIdeal E A d) (b : Γ ⊢[PRAAx] fullIdeal E B d)
    (hit : Γ ⊢[PRAAx] homothetyBit E e d D A B ≐ one)
    (iz : Γ ⊢[PRAAx] integerRect Z d one) (mz : Γ ⊢[PRAAx] latticeMem A d Z)
    (lz : Γ ⊢[PRAAx] neg (vecZero Z d)) :
    let Y := receiveMember E e d D A B Z
    Γ ⊢[PRAAx] matEq (sendMember E e d D A B Y) Z d one := by
  ipra_rcases receive_member ord a b hit iz mz lz as ⟨iy,my,ly,_,p⟩
  ipra_rcases send_member ord a b hit iy my ly as ⟨_,_,_,_,q⟩
  exact cancel_scale b.andE₂.andE₁ (matEq_trans (matEq_symm q) p)

theorem receive_send (ord : Γ ⊢[PRAAx] orderData E e d D)
    (a : Γ ⊢[PRAAx] fullIdeal E A d) (b : Γ ⊢[PRAAx] fullIdeal E B d)
    (hit : Γ ⊢[PRAAx] homothetyBit E e d D A B ≐ one)
    (iy : Γ ⊢[PRAAx] integerRect Y d one) (my : Γ ⊢[PRAAx] latticeMem B d Y)
    (ly : Γ ⊢[PRAAx] neg (vecZero Y d)) :
    let Z := sendMember E e d D A B Y
    Γ ⊢[PRAAx] matEq (receiveMember E e d D A B Z) Y d one := by
  have h := homothetyBit_spec ord.andE₂.andE₁ ord.andE₂.andE₂.andE₂.andE₂
    a.andE₁ a.andE₂.andE₁ b.andE₁ b.andE₂.andE₁ hit
  ipra_rcases send_member ord a b hit iy my ly as ⟨iz,mz,lz,_,p⟩
  ipra_rcases receive_member ord a b hit iz mz lz as ⟨_,_,_,_,q⟩
  exact cancel_left (norm_nonzero ord.andE₁ h.andE₂.andE₁) (matEq_trans q (matEq_symm p))

theorem subideal_image (ord : Γ ⊢[PRAAx] orderData E e d D)
    (a : Γ ⊢[PRAAx] fullIdeal E A d) (b : Γ ⊢[PRAAx] fullIdeal E B d)
    (hit : Γ ⊢[PRAAx] homothetyBit E e d D A B ≐ one)
    (c : Γ ⊢[PRAAx] fullIdeal E C d) (inc : Γ ⊢[PRAAx] columnsIn C A d d)
    (iy : Γ ⊢[PRAAx] integerRect Y d one) (my : Γ ⊢[PRAAx] latticeMem B d Y)
    (ly : Γ ⊢[PRAAx] neg (vecZero Y d)) :
    let Z := sendMember E e d D A B Y
    Γ ⊢[PRAAx] integerRect Z d one ⋏ latticeMem A d Z ⋏ latticeMem C d Z ⋏ neg (vecZero Z d) ⋏
      (relativeSize E C d Z ≐ relativeIndex C A d * relativeSize E B d Y) := by
  ipra_rcases send_member ord a b hit iy my ly as ⟨iz,mz,lz,size,_⟩
  have h := subideal_member ord a c inc iz mz
  exact ipra_and [iz,mz,h.andE₁,lz,h.andE₂.eqTrans (congrMul (.eqRefl _) size.eqSymm)]

theorem subideal_preimage (ord : Γ ⊢[PRAAx] orderData E e d D)
    (a : Γ ⊢[PRAAx] fullIdeal E A d) (b : Γ ⊢[PRAAx] fullIdeal E B d)
    (hit : Γ ⊢[PRAAx] homothetyBit E e d D A B ≐ one)
    (c : Γ ⊢[PRAAx] fullIdeal E C d) (inc : Γ ⊢[PRAAx] columnsIn C A d d)
    (iz : Γ ⊢[PRAAx] integerRect Z d one) (mz : Γ ⊢[PRAAx] latticeMem A d Z)
    (lz : Γ ⊢[PRAAx] neg (vecZero Z d)) :
    let Y := receiveMember E e d D A B Z
    Γ ⊢[PRAAx] integerRect Y d one ⋏ latticeMem B d Y ⋏ neg (vecZero Y d) ⋏
      (relativeSize E C d Z ≐ relativeIndex C A d * relativeSize E B d Y) ⋏
      matEq (sendMember E e d D A B Y) Z d one := by
  ipra_rcases receive_member ord a b hit iz mz lz as ⟨iy,my,ly,size,_⟩
  have h := subideal_member ord a c inc iz mz
  exact ipra_and [iy,my,ly,h.andE₂.eqTrans (congrMul (.eqRefl _) size.eqSymm),
    send_receive ord a b hit iz mz lz]

#print axioms send_receive
#print axioms receive_send
#print axioms subideal_image
#print axioms subideal_preimage

end LeanProofs.IPRA.Analysis.RationalIntegralRepresentation
