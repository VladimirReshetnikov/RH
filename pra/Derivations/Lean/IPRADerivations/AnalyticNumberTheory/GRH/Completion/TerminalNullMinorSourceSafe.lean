import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullMinorSourceBounds
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullMinorSourceImage

/-! Each local slot bound extends to the assembled prefix. The two
indices remain parameters of the quantifier-free induction. -/

set_option autoImplicit false
set_option maxHeartbeats 2000000
set_option maxRecDepth 7200

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.MinorSource

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry sequence subst_sequence sequence_decode)
open LeanProofs.IPRA.Foundations.SequenceComposition (entry_congr)
open MinorAxis (setup subst_setup setup_at sField vField)
open MinorSite (count)

variable {n : ℕ} {Γ : List (Fm PTm n)}

theorem local_layout (T D Z Q Y G C m N s : PTm n)
    (a : Γ ⊢[PRAAx] setup T D Q) (h : Γ ⊢[PRAAx] shared T D Z Q Y G C m N)
    (hs : Γ ⊢[PRAAx] lt s Q) :
    Γ ⊢[PRAAx] slotLayout Q N (sField (entry T s)) (vField (entry T s)) (count D s) := by
  have e := (shared_at _ _ _ _ _ _ _ _ _ _ h hs).andE₂
  ipra_rw [e.andE₁.eqSymm,e.andE₂.andE₁.eqSymm] using [subst_slotLayout]
  exact (setup_at _ _ _ _ a hs).andE₁

theorem safe_step (T D Q N s j i : PTm n)
    (a : Γ ⊢[PRAAx] lt j (width D s) ⟶ safe Q N (sites T D s) (targets T D s) j i)
    (h : Γ ⊢[PRAAx] slotLayout Q N (sField (entry T s)) (vField (entry T s)) (count D s)) :
    Γ ⊢[PRAAx] lt j (width D (succ s)) ⟶ safe Q N (sites T D (succ s)) (targets T D (succ s)) j i := by
  ipra_rw [width_succ D s,sites_succ T D s,targets_succ T D s] using [subst_safe]
  exact .impI (safe_join _ _ _ _ _ _ _ _ _ _ a.wk h.wk Prf.hyp0)

theorem safe_prefix (T D Z Q Y G C m N j i k : PTm n)
    (a : Γ ⊢[PRAAx] setup T D Q) (h : Γ ⊢[PRAAx] shared T D Z Q Y G C m N)
    (hk : Γ ⊢[PRAAx] le k Q) :
    Γ ⊢[PRAAx] lt j (width D k) ⟶ safe Q N (sites T D k) (targets T D k) j i := by
  ipra_induct_upto k (by simp [safe,lt,le,Fm.QF]) using [subst_width,subst_safe,subst_sites,subst_targets]
  · exact .impI (.botE _ (lt_irrefl _ _ (lt_of_le_of_lt (zero_le _) (lt_congr (.eqRefl _)
      (width_zero D) Prf.hyp0))))
  · ipra_step [ih,hs] with [a,h,hk] using [subst_width,subst_safe,subst_sites,subst_targets,
      subst_setup,subst_shared]
    exact safe_step _ _ _ _ _ _ _ ih
      (local_layout _ _ _ _ _ _ _ _ _ _ a h (lt_of_lt_of_le hs hk))

#print axioms local_layout
#print axioms safe_step
#print axioms safe_prefix

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.MinorSource
