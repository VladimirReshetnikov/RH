import IPRADerivations.Analysis.LinearAlgebra.Local.RationalMatrixAlgebra

/-! # Three blocks for the prime factors

The first block consists of factors of degree p at most both
cutoffs. The second adds all remaining degrees up to v. The third
keeps larger degrees for the proof of coverage. -/

set_option autoImplicit false
set_option maxRecDepth 12000

namespace LeanProofs.IPRA.Analysis.RationalIntegralRepresentation

open_ipra
open RationalMatrixAlgebra (condVal subst_condVal condVal_one condVal_zero)

variable {n : ℕ} {Γ : List (Fm PTm n)} {p q v B : PTm n}

def kernelSlot (p q v B : PTm n) :=
  condVal (eqb (monus q v) zero)
    (monus one (eqb (pairT q (monus q B)) (pairT p zero))) two

ipra_subst kernelSlot [subst_condVal,subst_eqb,subst_pairT]

private theorem small_slot (p B : PTm n) (h : Γ ⊢[PRAAx] le q v) :
    Γ ⊢[PRAAx] kernelSlot p q v B ≐ monus one (eqb (pairT q (monus q B)) (pairT p zero)) :=
  condVal_one (eqb_of_eq h)

private theorem large_slot (p B : PTm n) (h : Γ ⊢[PRAAx] neg (le q v)) :
    Γ ⊢[PRAAx] kernelSlot p q v B ≐ two :=
  condVal_zero (eqb_of_ne h)

theorem kernelSlot_bound (p q v B : PTm n) : Γ ⊢[PRAAx] lt (kernelSlot p q v B) (succ two) := by
  apply Order.lt_succ_of_le
  ipra_cases (eq_or_ne (monus q v) zero) as [fit,off]
  · exact le_congr (small_slot p B fit).eqSymm (.eqRefl _)
      (le_trans (Common.monus_le_self _ _) Common.one_le_two)
  · exact le_congr (large_slot p B off).eqSymm (.eqRefl _) (le_refl two)

theorem kernelSlot_fit (p q v B : PTm n) :
    Γ ⊢[PRAAx] Fm.iff (lt (kernelSlot p q v B) two) (le q v) := by
  refine .iffI (.impI ?_) (.impI ?_)
  · exact .orE (eq_or_ne (monus q v) zero) Prf.hyp0
      (lt_irrefl two _ (lt_congr (large_slot p B Prf.hyp0) (.eqRefl _) Prf.hyp1))
  · exact lt_congr (small_slot p B Prf.hyp0).eqSymm (.eqRefl _)
      (Order.lt_succ_of_le (Common.monus_le_self _ _))

theorem kernelSlot_first (p q v B : PTm n) :
    Γ ⊢[PRAAx] Fm.iff (lt (kernelSlot p q v B) one) (le q v ⋏ q ≐ p ⋏ le q B) := by
  refine .iffI ?_ ?_
  · ipra_enter [first]
    have fit := (kernelSlot_fit p q v B).iffMp (lt_of_lt_of_le first Common.one_le_two)
    have eq := le_antisymm (Order.le_of_lt_succ first) (zero_le _)
    exact .andI fit (pair_components (Common.eq_of_eqb_compl_zero
      ((small_slot p B fit).eqSymm.eqTrans eq)))
  · ipra_enter [h]
    have eq := (small_slot p B h.andE₁).eqTrans
      (Common.eqb_compl_zero_of_eq (congrPairT h.andE₂.andE₁ h.andE₂.andE₂))
    exact lt_congr eq.eqSymm (.eqRefl _) (le_refl one)

#print axioms subst_kernelSlot
#print axioms kernelSlot_bound
#print axioms kernelSlot_fit
#print axioms kernelSlot_first

end LeanProofs.IPRA.Analysis.RationalIntegralRepresentation
