import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullMinorSourcePoints

/-! Transport the site layout and read the sampled left action and
the unchanged direction factor from their original site records. -/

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
open MinorAxis (xField eField gField cField setup setup_at subst_setup siteLayout action)
open MinorSite (prefixDiagram subst_prefixDiagram prefixActions subst_prefixActions)

variable {n : ℕ} {Γ : List (Fm PTm n)}

theorem layout_transport (t u D r : PTm n) (e : Γ ⊢[PRAAx] sndT t ≐ sndT u)
    (old : Γ ⊢[PRAAx] siteLayout u D r) : Γ ⊢[PRAAx] siteLayout t D r := by
  unfold siteLayout qField nField sField vField eField mField
  ipra_rw [e] using [subst_slotLayout,subst_prefixDiagram]
  exact old

theorem setup_sample (T D Q b z : PTm n) (h : Γ ⊢[PRAAx] setup T D Q) :
    Γ ⊢[PRAAx] setup (sample T Q b z) D Q := by
  unfold setup
  ipra_enter [hs] with [h] using [subst_setup,subst_sample]
  ipra_scope s sh Δ shifting [T,b,z]
  exact layout_transport _ _ _ _ (sample_tail T' _ b' z' _ hs) (setup_at _ _ _ _ h hs)

theorem factor_sample (T Q b z s r : PTm n) (hs : Γ ⊢[PRAAx] lt s Q) :
    Γ ⊢[PRAAx] MinorAxis.factor (entry (sample T Q b z) s) r ≐ MinorAxis.factor (entry T s) r := by
  unfold MinorAxis.factor gField cField sField vField
  ipra_rw [sample_tail T Q b z s hs] using [MinorSubst.subst_factorProduct]

theorem action_sample (T Q b z s r : PTm n) (hs : Γ ⊢[PRAAx] lt s Q) :
    let t := entry T s
    Γ ⊢[PRAAx] action (entry (sample T Q b z) s) r ≐
      prefixActions (source t b z) (mField t) (sField t) (vField t) r := by
  unfold action mField sField vField
  ipra_rw [sample_source T Q b z s hs,sample_tail T Q b z s hs]
    using [subst_prefixActions,MinorAxis.subst_xField]

#print axioms layout_transport
#print axioms setup_sample
#print axioms factor_sample
#print axioms action_sample

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.MinorSource
