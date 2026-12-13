import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullMinorSourceCoherence

/-! Derive global slot bounds even when only the active right addresses
are shared by the sites. -/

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

theorem coherent_prefix (T D Z Q Y G C m N j i k : PTm n)
    (a : Γ ⊢[PRAAx] setup T D Q) (h : Γ ⊢[PRAAx] coherent T D Z Q Y G C m N)
    (hk : Γ ⊢[PRAAx] le k Q) :
    Γ ⊢[PRAAx] lt j (width D k) ⟶ safe Q N (sites T D k) (targets T D k) j i := by
  ipra_induct_upto k (by simp [safe,lt,le,Fm.QF]) using [subst_width,subst_safe,subst_sites,subst_targets]
  · exact .impI (.botE _ (lt_irrefl _ _ (lt_of_le_of_lt (zero_le _) (lt_congr (.eqRefl _)
      (width_zero D) Prf.hyp0))))
  · ipra_step [ih,hs] with [a,h,hk] using [subst_width,subst_safe,subst_sites,subst_targets,
      subst_setup,subst_coherent]
    exact safe_step _ _ _ _ _ _ _ ih
      (coherent_local _ _ _ _ _ _ _ _ _ _ a h (lt_of_lt_of_le hs hk))


theorem coherent_layout (T D Z Q Y G C m N : PTm n)
    (a : Γ ⊢[PRAAx] setup T D Q) (h : Γ ⊢[PRAAx] coherent T D Z Q Y G C m N) :
    Γ ⊢[PRAAx] layout T D Q N := by
  unfold layout slotLayout
  ipra_enter [hj] with [a,h] using [subst_coherent,subst_setup,subst_sites,subst_targets,subst_width]
  have e := (coherent_prefix _ _ _ _ _ _ _ _ _ _ zero _ a h (le_refl _)).impE hj
  refine .andI e.andE₁ (.andI e.andE₂.andE₁ ?_)
  unfold TerminalFillingKronecker.labelRange
  ipra_enter [hi] with [a,h,hj] using [subst_coherent,subst_setup,subst_sites,subst_targets,
    subst_width,subst_entry]
  exact ((coherent_prefix _ _ _ _ _ _ _ _ _ _ _ _ a h (le_refl _)).impE hj).andE₂.andE₂.impE hi

#print axioms coherent_prefix
#print axioms coherent_layout

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.MinorSource
