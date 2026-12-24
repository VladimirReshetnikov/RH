import IPRADerivations.Analysis.LinearAlgebra.Local.RationalUnitSpan
import IPRADerivations.Analysis.LinearAlgebra.Local.RationalClassRow

/-! # Rows of size one in a single class

A row of size one forces its class to be principal. Within that
class any two such generators divide one another, so their occupied
words agree. -/

set_option autoImplicit false
set_option maxRecDepth 12000

namespace LeanProofs.IPRA.Analysis.RationalIntegralRepresentation

open_ipra
open RationalMatrixAlgebra (identityMat)

variable {Γ : List (Fm PTm 1)} {E e d D A v i k l : PTm 1}

theorem block_unit_unique (ord : Γ ⊢[PRAAx] orderData E e d D)
    (a : Γ ⊢[PRAAx] fullIdeal E A d)
    (hk : Γ ⊢[PRAAx] occupied E e d D A v k)
    (hl : Γ ⊢[PRAAx] occupied E e d D A v l)
    (sk : Γ ⊢[PRAAx] blockSize E e d D A v k ≐ one)
    (sl : Γ ⊢[PRAAx] blockSize E e d D A v l ≐ one) :
    Γ ⊢[PRAAx] k ≐ l := by
  ipra_rcases block_spec ord a hk as ⟨ix,mx,lx,_,_⟩
  ipra_rcases block_spec ord a hl as ⟨iy,my,ly,_,_⟩
  exact block_unique ord a hk hl (.andI (unit_divides ord a ix mx sk lx iy my)
    (unit_divides ord a iy my sl ly ix mx))

theorem class_unit_address (ord : Γ ⊢[PRAAx] orderData E e d D)
    (h : Γ ⊢[PRAAx] classRow E e d D v i k ≐ one)
    (size : Γ ⊢[PRAAx] classSize E e d D v i k ≐ one) :
    Γ ⊢[PRAAx] i ≐ classIndex E e d D (identityMat d) := by
  ipra_rcases (classRow_iff _ _ _ _ _ _ _).iffMp h as ⟨hi,hk⟩
  have a := (class_entry ord hi).andE₂.andE₁
  ipra_rcases block_spec ord a hk as ⟨ix,mx,lx,_,_⟩
  have eq := unit_homothety ord a ix mx size lx
  exact (classBit_spec hi).andE₂.eqSymm.eqTrans (classIndex_eq ord a (order_ideal ord) eq)

theorem class_unit_word (ord : Γ ⊢[PRAAx] orderData E e d D)
    (hk : Γ ⊢[PRAAx] classRow E e d D v i k ≐ one)
    (hl : Γ ⊢[PRAAx] classRow E e d D v i l ≐ one)
    (sk : Γ ⊢[PRAAx] classSize E e d D v i k ≐ one)
    (sl : Γ ⊢[PRAAx] classSize E e d D v i l ≐ one) :
    Γ ⊢[PRAAx] k ≐ l := by
  ipra_rcases (classRow_iff _ _ _ _ _ _ _).iffMp hk as ⟨hi,on⟩
  have other := ((classRow_iff _ _ _ _ _ _ _).iffMp hl).andE₂
  exact block_unit_unique ord (class_entry ord hi).andE₂.andE₁ on other sk sl

#print axioms block_unit_unique
#print axioms class_unit_address
#print axioms class_unit_word

end LeanProofs.IPRA.Analysis.RationalIntegralRepresentation
