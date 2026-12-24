import IPRADerivations.Analysis.LinearAlgebra.Local.RationalHomothetyMember
import IPRADerivations.Analysis.LinearAlgebra.Local.RationalHomothetyPrincipal
import IPRADerivations.Analysis.LinearAlgebra.Local.RationalHomothetySize
import IPRADerivations.Analysis.LinearAlgebra.Local.RationalIdealClassList

/-! # Transport members from the chosen representative

Use the multiplier and integral change of generators returned by
the class comparison. Each nonzero member of the chosen lattice
maps into the input ideal with exactly the same relative size. -/

set_option autoImplicit false
set_option maxRecDepth 12000

namespace LeanProofs.IPRA.Analysis.RationalIntegralRepresentation

open_ipra
open RationalCosetCode (latticeMem factorMatrix subst_factorMatrix)
open RationalIntegralAdjugate (weight)
open RationalIntegralBlocks (integerRect)
open RationalMatrixAlgebra (matEq)
open RationalMatrixScaling (scaleMat)
open RationalOrthogonalBasis (vecZero)
open RationalSignedInteger (natCode)
open RationalStarAlgebraTraceForm (algMul)

variable {n : ℕ} {Γ : List (Fm PTm n)} {E e d D A B Y P : PTm n}

def memberChange (E e d D A B : PTm n) :=
  factorMatrix (scaledTarget A B d) (multiplied E B d (multiplier E e d D A B)) d d

def sendMember (E e d D A B Y : PTm n) := moveMember A B d (memberChange E e d D A B) Y

ipra_subst memberChange [subst_factorMatrix,subst_scaledTarget,subst_multiplied,subst_multiplier]
ipra_subst sendMember [subst_moveMember,subst_memberChange]

theorem send_member (ord : Γ ⊢[PRAAx] orderData E e d D)
    (a : Γ ⊢[PRAAx] fullIdeal E A d) (b : Γ ⊢[PRAAx] fullIdeal E B d)
    (hit : Γ ⊢[PRAAx] homothetyBit E e d D A B ≐ one)
    (iy : Γ ⊢[PRAAx] integerRect Y d one) (mem : Γ ⊢[PRAAx] latticeMem B d Y)
    (ly : Γ ⊢[PRAAx] neg (vecZero Y d)) :
    let X := multiplier E e d D A B
    let Z := sendMember E e d D A B Y
    Γ ⊢[PRAAx] integerRect Z d one ⋏ latticeMem A d Z ⋏ neg (vecZero Z d) ⋏
      (relativeSize E B d Y ≐ relativeSize E A d Z) ⋏
      matEq (algMul E d X Y) (scaleMat (natCode (weight B d)) Z d one) d one := by
  ipra_rcases homothetyBit_spec ord.andE₂.andE₁ ord.andE₂.andE₂.andE₂.andE₂
    a.andE₁ a.andE₂.andE₁ b.andE₁ b.andE₂.andE₁ hit as ⟨ix,lx,_,span⟩
  ipra_rcases move_member ord a b iy mem span as ⟨iz,mz,eq⟩
  exact ipra_and [iz,mz,image_live ord.andE₁ lx ly eq,
    homothety_size ord a b ix iy iz mem mz span eq,eq]

theorem send_principal (ord : Γ ⊢[PRAAx] orderData E e d D)
    (a : Γ ⊢[PRAAx] fullIdeal E A d) (b : Γ ⊢[PRAAx] fullIdeal E B d)
    (hit : Γ ⊢[PRAAx] homothetyBit E e d D A B ≐ one)
    (iy : Γ ⊢[PRAAx] integerRect Y d one) (my : Γ ⊢[PRAAx] latticeMem B d Y)
    (ly : Γ ⊢[PRAAx] neg (vecZero Y d))
    (ip : Γ ⊢[PRAAx] integerRect P d one) (mp : Γ ⊢[PRAAx] latticeMem B d P)
    (lp : Γ ⊢[PRAAx] neg (vecZero P d)) :
    Γ ⊢[PRAAx] Fm.iff (samePrincipal E d Y P)
      (samePrincipal E d (sendMember E e d D A B Y) (sendMember E e d D A B P)) := by
  have h := homothetyBit_spec ord.andE₂.andE₁ ord.andE₂.andE₂.andE₂.andE₂
    a.andE₁ a.andE₂.andE₁ b.andE₁ b.andE₂.andE₁ hit
  ipra_rcases send_member ord a b hit iy my ly as ⟨iz,_,_,_,y⟩
  ipra_rcases send_member ord a b hit ip mp lp as ⟨iq,_,_,_,p⟩
  exact homothety_principal ord h.andE₂.andE₁ b.andE₂.andE₁ iy iz ip iq ly lp y p

theorem send_class_member (ord : Γ ⊢[PRAAx] orderData E e d D)
    (a : Γ ⊢[PRAAx] fullIdeal E A d)
    (iy : Γ ⊢[PRAAx] integerRect Y d one)
    (mem : Γ ⊢[PRAAx] latticeMem (classBasis d D (classIndex E e d D A)) d Y)
    (ly : Γ ⊢[PRAAx] neg (vecZero Y d)) :
    let B := classBasis d D (classIndex E e d D A)
    let Z := sendMember E e d D A B Y
    Γ ⊢[PRAAx] integerRect Z d one ⋏ latticeMem A d Z ⋏ neg (vecZero Z d) ⋏
      (relativeSize E B d Y ≐ relativeSize E A d Z) := by
  ipra_rcases class_list ord a as ⟨_,hit,eq⟩
  have b := (class_entry ord hit).andE₂.andE₁
  ipra_rcases send_member ord a b eq iy mem ly as ⟨iz,mz,lz,size,_⟩
  exact ipra_and [iz,mz,lz,size]

#print axioms subst_memberChange
#print axioms subst_sendMember
#print axioms send_member
#print axioms send_principal
#print axioms send_class_member

end LeanProofs.IPRA.Analysis.RationalIntegralRepresentation
