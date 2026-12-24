import IPRADerivations.Analysis.LinearAlgebra.Local.RationalPrincipalDigits
import IPRADerivations.Analysis.LinearAlgebra.Local.RationalTranslateRigidity

/-! # Distinct principal ideals from the integer root box

The translated columns are nonzero and integral. A single
principal membership between two samples recovers the same
input code, even before taking a quotient by the unit group. -/

set_option autoImplicit false
set_option maxRecDepth 12000

namespace LeanProofs.IPRA.Analysis.RationalIntegralRepresentation

open_ipra
open LeanProofs.IPRA.Foundations.IntegerRoot (root subst_root positive)
open RationalIntegralBlocks (integerRect)
open RationalOrthogonalBasis (vecZero)

variable {n : ℕ} {Γ : List (Fm PTm n)} {E e d D y i j : PTm n}

def principalSample (e d D y i : PTm n) :=
  unitTranslate e d D (root y d) (principalDigit d y i)

ipra_subst principalSample [subst_unitTranslate,subst_root,subst_principalDigit]

theorem sample_integer (ord : Γ ⊢[PRAAx] orderData E e d D) (y i : PTm n) :
    Γ ⊢[PRAAx] integerRect (principalSample e d D y i) d one :=
  translate_integer D _ ord.andE₂.andE₂.andE₁ (principalDigit_integer d y i)

theorem sample_live (ord : Γ ⊢[PRAAx] orderData E e d D) (hy : Γ ⊢[PRAAx] le one y) (i : PTm n) :
    Γ ⊢[PRAAx] neg (vecZero (principalSample e d D y i) d) :=
  translate_live ord (positive hy ord.andE₂.andE₂.andE₂.andE₂)
    (principalDigit_integer d y i) (principalDigit_height d y i)

theorem sample_distinct (ord : Γ ⊢[PRAAx] orderData E e d D) (hy : Γ ⊢[PRAAx] le one y)
    (hi : Γ ⊢[PRAAx] lt i y) (hj : Γ ⊢[PRAAx] lt j y)
    (h : Γ ⊢[PRAAx] principalMem E d (principalSample e d D y i) (principalSample e d D y j)) :
    Γ ⊢[PRAAx] i ≐ j := by
  have hd := ord.andE₂.andE₂.andE₂.andE₂
  exact principalDigit_injective hd hi hj (translate_rigid ord (positive hy hd)
    (principalDigit_integer d y i) (principalDigit_height d y i)
    (principalDigit_integer d y j) (principalDigit_height d y j) h)

#print axioms sample_integer
#print axioms sample_live
#print axioms sample_distinct

end LeanProofs.IPRA.Analysis.RationalIntegralRepresentation
