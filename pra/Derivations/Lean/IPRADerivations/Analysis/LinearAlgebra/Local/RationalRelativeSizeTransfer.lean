import IPRADerivations.Analysis.LinearAlgebra.Local.RationalHomothetyPreimage

/-! # Relative sizes in both directions of a homothety

The size comparisons apply to every member, including zero. -/

set_option autoImplicit false
set_option maxRecDepth 12000

namespace LeanProofs.IPRA.Analysis.RationalIntegralRepresentation

open_ipra
open RationalCosetCode (latticeMem)
open RationalIntegralAdjugate (weight)
open RationalIntegralBlocks (integerRect)

variable {n : ℕ} {Γ : List (Fm PTm n)} {E e d D A B Y Z : PTm n}

theorem transfer_size (ord : Γ ⊢[PRAAx] orderData E e d D)
    (a : Γ ⊢[PRAAx] fullIdeal E A d) (b : Γ ⊢[PRAAx] fullIdeal E B d)
    (hit : Γ ⊢[PRAAx] homothetyBit E e d D A B ≐ one)
    (iz : Γ ⊢[PRAAx] integerRect Z d one) (mz : Γ ⊢[PRAAx] latticeMem A d Z) :
    let Y := receiveMember E e d D A B Z
    Γ ⊢[PRAAx] integerRect Y d one ⋏ latticeMem B d Y ⋏
      (relativeSize E B d Y ≐ relativeSize E A d Z) := by
  ipra_rcases homothetyBit_spec ord.andE₂.andE₁ ord.andE₂.andE₂.andE₂.andE₂
    a.andE₁ a.andE₂.andE₁ b.andE₁ b.andE₂.andE₁ hit as ⟨ix,_,_,span⟩
  ipra_rcases preimage_member (b := weight B d) ord a b iz mz span as ⟨iy,my,eq⟩
  exact ipra_and [iy,my,homothety_size ord a b ix iy iz my mz span eq]

theorem send_size (ord : Γ ⊢[PRAAx] orderData E e d D)
    (a : Γ ⊢[PRAAx] fullIdeal E A d) (b : Γ ⊢[PRAAx] fullIdeal E B d)
    (hit : Γ ⊢[PRAAx] homothetyBit E e d D A B ≐ one)
    (iy : Γ ⊢[PRAAx] integerRect Y d one) (my : Γ ⊢[PRAAx] latticeMem B d Y) :
    let Z := sendMember E e d D A B Y
    Γ ⊢[PRAAx] integerRect Z d one ⋏ latticeMem A d Z ⋏
      (relativeSize E B d Y ≐ relativeSize E A d Z) := by
  ipra_rcases homothetyBit_spec ord.andE₂.andE₁ ord.andE₂.andE₂.andE₂.andE₂
    a.andE₁ a.andE₂.andE₁ b.andE₁ b.andE₂.andE₁ hit as ⟨ix,_,_,span⟩
  ipra_rcases move_member ord a b iy my span as ⟨iz,mz,eq⟩
  exact ipra_and [iz,mz,homothety_size ord a b ix iy iz my mz span eq]

#print axioms transfer_size
#print axioms send_size

end LeanProofs.IPRA.Analysis.RationalIntegralRepresentation
