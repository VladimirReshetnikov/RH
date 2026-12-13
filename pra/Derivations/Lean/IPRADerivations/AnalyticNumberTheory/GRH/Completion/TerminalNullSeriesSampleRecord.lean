import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullSeriesSampleShape

/-! Every record in the actual series uses the shared fraction
at the same index, unless its summand has vanished. -/

set_option autoImplicit false
set_option maxHeartbeats 1700000
set_option maxRecDepth 7300

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry sequence subst_sequence sequence_decode)
open RationalArithmetic (multiply subst_multiply select_zero select_one)
open RationalAlgebra (multiply_congr)
open RationalGaussianEmbedding (scalarZero subst_scalarZero)
open TerminalJetExponential (multiply_zero_left multiply_zero_right)
variable {n : ℕ} {Γ : List (Fm PTm n)}

def sampleRecords (p V D I W N A J B m R k r H G Z C U : PTm n) :=
  seriesRecords p V D I W N A J B m R k r H (spotTables p N J m R k H G Z C U)

theorem sample_records_shared {Δ : List (Fm PTm 1)}
    (p V D I W N A J B m R k r H G Z C U s : PTm 1)
    (hs : Δ ⊢[PRAAx] lt s (seriesCount p N J m R H)) :
    Δ ⊢[PRAAx] sharedOrEmpty (entry (sampleRecords p V D I W N A J B m R k r H G Z C U) s)
      (entry (sharedBasis p V D I N J m R k H G Z C) s) := by
  let T := seriesStride p N J m R H
  let Y := spotTables p N J m R k H G Z C U
  exact routed_shared p V D I W N A J B m R k r (quo s T) (rem s T) (entry Y s) G Z C U _ _
    (spot_table_at _ _ _ _ _ _ _ _ _ _ _ _ hs)
    (series_record_at _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hs)
    (shared_basis_at _ _ _ _ _ _ _ _ _ _ _ _ _ _ hs)

ipra_subst sampleRecords [seriesRecords,spotTables,pairVector]

#print axioms sample_records_shared

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame
