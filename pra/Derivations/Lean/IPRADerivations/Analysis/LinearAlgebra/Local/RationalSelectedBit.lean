import IPRADerivations.Analysis.LinearAlgebra.Local.RationalPassesBit

/-! # Deciding selection by a product of comparison bits

The input must be balanced and pass every indexed trial. The product
uses the same packed parameters as the family of candidate columns. -/

set_option autoImplicit false
set_option maxRecDepth 12000

namespace LeanProofs.IPRA.Analysis.RationalIntegralRepresentation

open_ipra
open LeanProofs.IPRA.Foundations
open BooleanBits FiniteQueryTable
open private product_cases from IPRADerivations.Foundations.SignedLexBit

variable {n : ℕ} {Γ : List (Fm PTm n)} {E e d D C X : PTm n}

def selectedBit (E e d D C X : PTm n) :=
  balancedBit E d C X * ap2 (prodF passesBody) (trials d D C) (selectionData E e d D C X)

ipra_subst selectedBit [subst_balancedBit,subst_ap2,subst_trials,subst_selectionData]

theorem passesProduct_cases (E e d D C X : PTm n) :
    Γ ⊢[PRAAx] Bit (ap2 (prodF passesBody) (trials d D C) (selectionData E e d D C X)) := by
  apply product_cases
  ipra_enter [_hk] using [subst_selectionData]
  exact passesBody_le _ _ _ _ _ _ _

theorem selectedBit_cases (E e d D C X : PTm n) :
    Γ ⊢[PRAAx] Bit (selectedBit E e d D C X) :=
  band_bit (balancedBit_cases E d C X) (passesProduct_cases E e d D C X)

theorem selected_of_bit (h : Γ ⊢[PRAAx] selectedBit E e d D C X ≐ one) :
    Γ ⊢[PRAAx] selected E e d D C X := by
  have both := (band_iff (balancedBit_cases E d C X) (passesProduct_cases E e d D C X)).iffMp h
  refine .andI ((balancedBit_iff E d C X).iffMp both.andE₁) ?_
  have all := both.andE₂
  ipra_enter [hk] with [all] using [subst_ap2,subst_selectionData,subst_trials,subst_passes]
  have p := table_entry passesBody (passesBody_le _ _ _ _ _ _ _) hk all
  exact (passesBit_iff _ _ _ _ _ _ _).iffMp ((passesBody_at _ _ _ _ _ _ _).eqSymm.eqTrans p)

theorem bit_of_selected (h : Γ ⊢[PRAAx] selected E e d D C X) :
    Γ ⊢[PRAAx] selectedBit E e d D C X ≐ one := by
  refine BoundedFormulas.and_both ((balancedBit_iff E d C X).iffMpr h.andE₁) ?_
  apply table_good
  ipra_enter [hk] with [h] using [subst_selected,subst_selectionData,subst_trials]
  exact (passesBody_at _ _ _ _ _ _ _).eqTrans
    ((passesBit_iff _ _ _ _ _ _ _).iffMpr (selected_passes h hk))

theorem selectedBit_iff (E e d D C X : PTm n) :
    Γ ⊢[PRAAx] Fm.iff (selectedBit E e d D C X ≐ one) (selected E e d D C X) :=
  Prf.iffI (.impI (selected_of_bit Prf.hyp0)) (.impI (bit_of_selected Prf.hyp0))

#print axioms subst_selectedBit
#print axioms passesProduct_cases
#print axioms selectedBit_cases
#print axioms selected_of_bit
#print axioms bit_of_selected
#print axioms selectedBit_iff

end LeanProofs.IPRA.Analysis.RationalIntegralRepresentation
