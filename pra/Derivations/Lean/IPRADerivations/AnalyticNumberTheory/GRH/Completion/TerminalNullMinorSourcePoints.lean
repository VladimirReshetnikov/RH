import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullMinorSourceBlocks

/-! At a sample point replace only the source assignment. The layout,
direction factors, selectors and global column labels stay fixed. -/

set_option autoImplicit false
set_option maxHeartbeats 2000000
set_option maxRecDepth 7200

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.MinorSource

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry sequence subst_sequence sequence_decode)
open LeanProofs.IPRA.Foundations.SequenceComposition (entry_congr)
open MinorAxis (qField nField mField sField vField subst_qField subst_nField subst_mField
  subst_sField subst_vField)
open MinorSite (count subst_count)
open LeanProofs.IPRA.Foundations.RuntimePermutationWords (digit subst_digit)
open MinorSubst (powerSites subst_powerSites)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def source (t b z : PTm n) := powerSites b z (qField t) (nField t) (mField t)
ipra_subst source

def sampleBody : PTm 2 :=
  let t := entry (fstT (var 1)) (var 0)
  let p := sndT (var 1)
  pairT (source t (fstT p) (sndT p)) (sndT t)

def sample (T Q b z : PTm n) := sequence sampleBody Q (pairT T (pairT b z))
ipra_subst sample

theorem sample_at (T Q b z s : PTm n) (hs : Γ ⊢[PRAAx] lt s Q) :
    Γ ⊢[PRAAx] entry (sample T Q b z) s ≐ pairT (source (entry T s) b z) (sndT (entry T s)) := by
  refine (sequence_decode sampleBody hs).eqTrans ?_
  ipra_eval [sampleBody,subst_source,subst_entry]

theorem sample_source (T Q b z s : PTm n) (hs : Γ ⊢[PRAAx] lt s Q) :
    Γ ⊢[PRAAx] MinorAxis.xField (entry (sample T Q b z) s) ≐ source (entry T s) b z :=
  (sample_at T Q b z s hs).fstE

theorem sample_tail (T Q b z s : PTm n) (hs : Γ ⊢[PRAAx] lt s Q) :
    Γ ⊢[PRAAx] sndT (entry (sample T Q b z) s) ≐ sndT (entry T s) :=
  (sample_at T Q b z s hs).sndE

#print axioms sample_at
#print axioms sample_source
#print axioms sample_tail

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.MinorSource
