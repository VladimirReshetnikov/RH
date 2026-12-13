import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullMinorAxisSurvival

/-! At each site use its retained digit and its existing global row labels.
Concatenate the resulting blocks in site order. -/

set_option autoImplicit false
set_option maxHeartbeats 2000000
set_option maxRecDepth 7200

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.MinorSource

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry sequence subst_sequence sequence_decode)
open LeanProofs.IPRA.Foundations.SequenceComposition (entry_congr)
open LeanProofs.IPRA.Foundations.SequenceComposition (length subst_length append subst_append
  append_left append_right append_length empty subst_empty empty_length)
open MinorAxis (qField nField mField sField vField subst_qField subst_nField subst_mField
  subst_sField subst_vField)
open MinorSite (count subst_count)
open LeanProofs.IPRA.Foundations.RuntimePermutationWords (digit subst_digit)
open MinorSubst (wordFilling subst_wordFilling)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def block (T D B w s : PTm n) :=
  let t := entry T s
  wordFilling false (nField t) (mField t) (sField t) (vField t) (count D s) (digit B w s)
ipra_subst block

theorem block_length (T D B w s : PTm n) :
    Γ ⊢[PRAAx] length (block T D B w s) ≐ count D s :=
  LeanProofs.IPRA.Foundations.MasterCertificate.sequence_length _ _ _

def step : PTm 3 :=
  let a := fstT (var 2)
  let b := sndT (var 2)
  append (var 1) (block (fstT a) (sndT a) (fstT b) (sndT b) (var 0))

def combined (T D B w k : PTm n) :=
  ap2 (rec2 empty step) k (pairT (pairT T D) (pairT B w))
ipra_subst combined

theorem combined_zero (T D B w : PTm n) :
    Γ ⊢[PRAAx] combined T D B w zero ≐ empty := by
  simpa only [combined,subst_empty] using
    rec2_zero (Γ := Γ) empty step (pairT (pairT T D) (pairT B w))

theorem combined_succ (T D B w k : PTm n) :
    Γ ⊢[PRAAx] combined T D B w (succ k) ≐ append (combined T D B w k) (block T D B w k) := by
  refine (rec2_succ empty step k (pairT (pairT T D) (pairT B w))).eqTrans ?_
  ipra_eval [step,subst_append,subst_block]

#print axioms block_length
#print axioms combined_zero
#print axioms combined_succ

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.MinorSource
