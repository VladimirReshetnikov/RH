import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullMinorSourceSafe

/-! The local layouts and common substitution supply the global slot
bounds and the required grid test for every horizon. -/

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

theorem global_layout (T D Z Q Y G C m N : PTm n)
    (a : Γ ⊢[PRAAx] setup T D Q) (h : Γ ⊢[PRAAx] shared T D Z Q Y G C m N) :
    Γ ⊢[PRAAx] layout T D Q N := by
  unfold layout slotLayout
  ipra_enter [hj] with [a,h] using [subst_shared,subst_setup,subst_sites,subst_targets,subst_width]
  have e := (safe_prefix _ _ _ _ _ _ _ _ _ _ zero _ a h (le_refl _)).impE hj
  refine .andI e.andE₁ (.andI e.andE₂.andE₁ ?_)
  unfold TerminalFillingKronecker.labelRange
  ipra_enter [hi] with [a,h,hj] using [subst_shared,subst_setup,subst_sites,subst_targets,
    subst_width,subst_entry]
  exact ((safe_prefix _ _ _ _ _ _ _ _ _ _ _ _ a h (le_refl _)).impE hj).andE₂.andE₂.impE hi

theorem all_samples (T D Z Q Y G C m N H : PTm n)
    (a : Γ ⊢[PRAAx] setup T D Q) (h : Γ ⊢[PRAAx] shared T D Z Q Y G C m N) :
    Γ ⊢[PRAAx] matchesGrid T D Z Q (succ (degree T D Q)) (image T D Q Y G C m N) H :=
  image_grid _ _ _ _ _ _ _ _ _ H h (global_layout _ _ _ _ _ _ _ _ _ a h)

#print axioms global_layout
#print axioms all_samples

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.MinorSource
