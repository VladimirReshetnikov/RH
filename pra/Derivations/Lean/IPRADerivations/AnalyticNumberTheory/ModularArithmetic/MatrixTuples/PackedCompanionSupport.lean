import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.MatrixTuples.PackedHessenbergCompanion
import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.MatrixTuples.PackedHessenbergSupport

/-! # At the label degree the supported companion is unique -/

set_option autoImplicit false

namespace LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic.PackedRectangle

open_ipra exports

variable {n : ℕ} {Γ : List (Fm PTm n)} {p N d A C z : PTm n} {S D : PTm 2}

theorem companion_hessenberg (h : Γ ⊢[PRAAx] companion p d C) :
    Γ ⊢[PRAAx] hessenberg p d C := by
  unfold hessenberg hessenbergColumn
  ipra_enter [hj,ij] with [h] using [subst_companion,subst_entry]
  exact (companion_at h (lt_of_le_of_lt ij hj) hj).eqTrans (Permutation.eqb_swap
    (.impI (.impI (Prf.hyp1.impE Prf.hyp0.eqSymm))) (.impI Prf.hyp0.eqSymm))

theorem homSupport_self (p N d C : PTm n) :
    Γ ⊢[PRAAx] homSupport p N d d C C ≐ one := by
  refine homSupport_intro ?_
  ipra_enter [_hm] using [subst_testTargets]
  refine testTargets_intro ?_
  ipra_enter [_hw,e] using [subst_size,subst_homCount]
  exact e

theorem supported_companion_eq (hp : Γ ⊢[PRAAx] le two p)
    (hd : Γ ⊢[PRAAx] le one d) (hn : Γ ⊢[PRAAx] le d N)
    (hc : Γ ⊢[PRAAx] lt C (size p d d)) (chart : Γ ⊢[PRAAx] rowChart S p d C z)
    (units : Γ ⊢[PRAAx] rightUnits S D p d z)
    (ha : Γ ⊢[PRAAx] lt A (size p d d)) (a : Γ ⊢[PRAAx] companion p d A)
    (h : Γ ⊢[PRAAx] homSupport p N d d A C ≐ one) : Γ ⊢[PRAAx] A ≐ C := by
  have e := hessenberg_map hp hd hd (companion_head hp ha hc a chart.andE₁)
    (companion_hessenberg chart.andE₁) chart units (.eqRefl _)
    ((mul_unit hp hc).eqTrans (unit_mul hp hc).eqSymm) (homSupport_nontrivial hp h hd hn ha)
  exact (mul_unit hp ha).eqSymm.eqTrans (e.eqTrans (unit_mul hp hc))

theorem companion_support_bit (hp : Γ ⊢[PRAAx] le two p)
    (hd : Γ ⊢[PRAAx] le one d) (hn : Γ ⊢[PRAAx] le d N)
    (hc : Γ ⊢[PRAAx] lt C (size p d d)) (chart : Γ ⊢[PRAAx] rowChart S p d C z)
    (units : Γ ⊢[PRAAx] rightUnits S D p d z)
    (ha : Γ ⊢[PRAAx] lt A (size p d d)) (a : Γ ⊢[PRAAx] companion p d A) :
    Γ ⊢[PRAAx] homSupport p N d d A C ≐ eqb A C := by
  ipra_cases (eq_or_ne A C) as [same,diff] with [hp,hd,hn,hc,chart,units,ha,a]
  · ipra_rw [same,eqb_of_eq (.eqRefl _)] using [subst_homSupport]
    exact homSupport_self _ _ _ _
  ipra_cases (homSupport_cases p N d d A C) as [off,on] with [hp,hd,hn,hc,chart,units,ha,a,diff]
  · exact off.eqTrans (eqb_of_ne diff).eqSymm
  exact .botE _ (diff.impE (supported_companion_eq hp hd hn hc chart units ha a on))

#print axioms homSupport_self
#print axioms companion_support_bit

end LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic.PackedRectangle
