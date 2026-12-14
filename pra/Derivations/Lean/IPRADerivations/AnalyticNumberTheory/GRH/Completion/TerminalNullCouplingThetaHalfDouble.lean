import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullCouplingThetaJetHalf

/-! Cancel a factor of two on reduced packed jets at an odd modulus. -/

set_option autoImplicit false
set_option maxHeartbeats 1900000
set_option maxRecDepth 7400

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.LiftSubst.Theta

open_ipra
open LeanProofs.IPRA.Algebra.FiniteSeries
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry sequence_decode)
open LeanProofs.IPRA.Foundations.SequenceComposition (entry_congr sequence_congr_bounded)
open ModularArithmetic (halfUnit subst_halfUnit)

variable {n : ℕ} {Γ : List (Fm PTm n)}

theorem half_double (q F N E : PTm n) (hq : Γ ⊢[PRAAx] le one q)
    (odd : Γ ⊢[PRAAx] rem q two ≐ one)
    (norm : Γ ⊢[PRAAx] jetAdd q F N (jetZero q F N) E ≐ E) :
    Γ ⊢[PRAAx] jetScale q F N (halfUnit q) (jetAdd q F N E E) ≐ E := by
  refine Prf.eqTrans ?_ ((jet_add_halves q F N E hq odd).eqTrans norm)
  apply sequence_congr_bounded jetScaleBody jetAddBody
  ipra_enter [hi] with [hq] using
    [subst_jetScaleData,subst_jetAddData,subst_halfUnit,subst_jetAdd,subst_jetScale]
  ipra_scope i sh Δ shifting [q,F,N,E]
  have half := jet_scale_at q' F' N' (halfUnit q') E' i hi
  refine (jet_scale_body _ _ _ _ _).eqTrans (Prf.eqTrans ?_ (jet_add_body _ _ _ _ _).eqSymm)
  refine (scalar_right_congr _ _ _ (jet_add_at _ _ _ _ _ _ hi)).eqTrans ?_
  exact (scalar_sum_vec _ _ _ _ _ hq).eqTrans (sum_congr _ _ half.eqSymm half.eqSymm)

#print axioms half_double

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.LiftSubst.Theta
