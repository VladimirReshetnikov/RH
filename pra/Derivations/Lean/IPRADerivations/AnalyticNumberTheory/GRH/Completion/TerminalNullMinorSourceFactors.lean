import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullMinorSourceTransport

/-! A common multiplicative factor can be taken outside every polynomial
sample on the source axis. -/

set_option autoImplicit false
set_option maxHeartbeats 2000000
set_option maxRecDepth 7200

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.MinorSource

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry sequence subst_sequence sequence_decode)
open LeanProofs.IPRA.Foundations.SequenceComposition (entry_congr)
open GaussianRationalFiniteProduct (product_congr_bounded)

variable {n : ℕ} {Γ : List (Fm PTm n)}

theorem factors_sample (T D Q b z : PTm n) :
    Γ ⊢[PRAAx] MinorAxis.factors (sample T Q b z) D Q ≐ MinorAxis.factors T D Q := by
  refine product_congr_bounded _ _ _ _ _ ?_
  ipra_enter [hs] using [MinorAxis.subst_data,subst_sample]
  exact (MinorAxis.factor_at _ _ _ _).eqTrans ((factor_sample _ _ _ _ _ _ hs).eqTrans
    (MinorAxis.factor_at _ _ _ _).eqSymm)

#print axioms factors_sample

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.MinorSource
