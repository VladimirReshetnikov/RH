import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullCouplingDigitList

/-! Bounded words encode the selected lists without duplication, even when
the list length or the number of available labels is zero. -/

set_option autoImplicit false

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.LiftSubst

open_ipra
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry)
open SourceCoefficientReductionRadix (eq_of_digits)
open TerminalFillingKronecker (labelRange substitutedExponent)
open TerminalRowMultiplicity (digitRows subst_digitRows digit_rows_at)

variable {n : ℕ} {Γ : List (Fm PTm n)}

theorem list_unique (r L E E' : PTm n) (h : Γ ⊢[PRAAx] lt E (pw r L))
    (h' : Γ ⊢[PRAAx] lt E' (pw r L))
    (e : Γ ⊢[PRAAx] Fm.all (lt (var 0) (Syn.shift L) ⟶
      entry (Syn.shift (digitRows r L E)) (var 0) ≐ entry (Syn.shift (digitRows r L E')) (var 0))) :
    Γ ⊢[PRAAx] E ≐ E' := by
  ipra_cases (lt_or_le zero L) as [live,empty] with [h,h',e]
  · have first := (list_labels r L E h).allE zero
    simp only [Fm.subst_imp,subst_lt,subst_entry,Syn.subst_inst_shift,Syn.subst_var,Syn.inst_zero] at first
    have hr := le_trans (Common.one_le_succ _) (first.impE live)
    refine eq_of_digits r L E E' hr h h' ?_
    simp only [Syn.shift,subst_digitRows] at e
    refine (digit_rows_at _ _ (N := Syn.shift L) Prf.hyp0).eqSymm.eqTrans ?_
    exact (e.allOpen.wk.impE Prf.hyp0).eqTrans (digit_rows_at _ _ Prf.hyp0)
  · have bound := (congrAp2 powF (le_antisymm empty (zero_le _)) (.eqRefl r)).eqTrans (pw_zero _)
    exact le_antisymm (le_trans (Common.le_of_lt_succ (lt_congr (.eqRefl _) bound h)) (zero_le _))
      (le_trans (Common.le_of_lt_succ (lt_congr (.eqRefl _) bound h')) (zero_le _))

theorem list_reencode (r L E : PTm n) (h : Γ ⊢[PRAAx] lt E (pw r L)) :
    Γ ⊢[PRAAx] substitutedExponent (digitRows r L E) r L ≐ E := by
  have encoded := list_encoding r L _ (list_labels r L E h)
  exact list_unique r L _ E encoded.andE₁ h encoded.andE₂

#print axioms list_unique
#print axioms list_reencode

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.LiftSubst
