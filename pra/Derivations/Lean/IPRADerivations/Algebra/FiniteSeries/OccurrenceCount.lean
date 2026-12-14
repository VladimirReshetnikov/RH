import IPRADerivations.Algebra.FiniteSeries.OccurrenceList

/-! # Reading the multiplicity of an address in a list with a common coefficient -/

set_option autoImplicit false
set_option maxHeartbeats 1400000
set_option maxRecDepth 7400

namespace LeanProofs.IPRA.Algebra.FiniteSeries

open_ipra
open Coefficients
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry)
open LeanProofs.IPRA.Foundations.SequenceComposition (entry_congr)

variable [Coefficients] {n : ℕ} {Γ : List (Fm PTm n)}

private theorem monomial_count_at (q F N e t C V b : PTm n)
    (ht : Γ ⊢[PRAAx] lt t N) (hz : Γ ⊢[PRAAx] coeffScale q F zero V ≐ coeffZero q F)
    (hc : Γ ⊢[PRAAx] C ≐ coeffScale q F one V) (hb : Γ ⊢[PRAAx] b ≐ eqb e t) :
    Γ ⊢[PRAAx] entry (jetMonomial q F N e C) t ≐ coeffScale q F b V := by
  ipra_cases (eq_or_ne e t) as [hit,miss] with [ht,hz,hc,hb]
  · ipra_rw [hb.eqTrans (eqb_of_eq hit)] using [subst_coeffScale]
    exact (jet_monomial_hit _ _ _ _ _ _ ht hit).eqTrans hc
  · ipra_rw [hb.eqTrans (eqb_of_ne miss)] using [subst_coeffScale]
    exact (jet_monomial_miss _ _ _ _ _ _ ht miss).eqTrans hz.eqSymm

/-- Each hit contributes one copy of V. Summing the numerical indicators
before scaling V preserves the contribution of all repeated addresses. -/
theorem eval_count_at (a c f : PTm 2) (q F N m x t y V : PTm n)
    (hq : Γ ⊢[PRAAx] le one q) (ht : Γ ⊢[PRAAx] lt t N)
    (hz : Γ ⊢[PRAAx] coeffScale q F zero V ≐ coeffZero q F)
    (rows : Γ ⊢[PRAAx] Fm.all (lt (var 0) (Syn.shift m) ⟶
      (inst2 c (var 0) (Syn.shift x) ≐ coeffScale (Syn.shift q) (Syn.shift F) one (Syn.shift V)) ⋏
      (inst2 f (var 0) (Syn.shift y) ≐ eqb (inst2 a (var 0) (Syn.shift x)) (Syn.shift t)))) :
    Γ ⊢[PRAAx] entry (evalOccurrences a c q F N m x) t ≐ coeffScale q F (ap2 (sumF f) m y) V := by
  ipra_induct_upto m using [subst_entry,subst_evalOccurrences,subst_coeffScale,subst_ap2]
  · ipra_rw [sum_zero] using [subst_coeffScale]
    exact (entry_congr (eval_occurrences_zero _ _ _ _ _ _) (.eqRefl _)).eqTrans
      ((jet_zero_at _ _ _ _ ht).eqTrans hz.eqSymm)
  · ipra_step [ih,hi] with [hq,ht,hz] using
      [subst_entry,subst_evalOccurrences,subst_coeffScale,subst_ap2,subst_coeffZero]
    have row := rows.allOpen.wk2.impE hi
    refine (entry_congr (eval_occurrences_succ _ _ _ _ _ _ _) (.eqRefl _)).eqTrans
      ((jet_add_at _ _ _ _ _ _ ht).eqTrans ?_)
    ipra_rw [sum_succ'] using [subst_coeffScale]
    refine .eqTrans ?_ (scalar_add_vec _ _ _ _ _ hq).eqSymm
    exact sum_congr _ _ ih (monomial_count_at _ _ _ _ _ _ _ _ ht hz row.andE₁ row.andE₂)

#print axioms eval_count_at

end LeanProofs.IPRA.Algebra.FiniteSeries
