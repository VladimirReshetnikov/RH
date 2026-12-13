import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullMinorMomentRead

/-! Read one row of the product-of-sites expansion as a natural
indicator. Only the two individual exponents must fit the horizon. -/

set_option autoImplicit false
set_option maxHeartbeats 2000000
set_option maxRecDepth 7200

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.MinorMoment

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry sequence subst_sequence sequence_decode)
open LeanProofs.IPRA.Foundations.SequenceComposition (entry_congr)
open LeanProofs.IPRA.Foundations.RuntimePermutationWords (digit subst_digit)
open MinorLift (gate subst_gate kernel subst_kernel left subst_left scalarBody scalar_at)

variable {n : ℕ} {Γ : List (Fm PTm n)}

theorem site (p J c F w U b e s : PTm n)
    (hj : Γ ⊢[PRAAx] le (digit b e s) U)
    (hl : Γ ⊢[PRAAx] le (quo (digit F w s) (siteWeight p J c s)) U) :
    Γ ⊢[PRAAx] visibleNat (indicator (siteWeight p J c s) (digit F w s) (digit b e s)) ≐
      GaussianRationalFubini.row coupled s (succ U) (pairT (left p J c F w U) (pairT b e)) := by
  refine (read_indicator _ _ _ _ hj hl).eqTrans ?_
  refine GaussianRationalFiniteSum.sum_congr_bounded _ _ _ _ _ ?_
  ipra_enter [_hu] using [subst_pairT,subst_observation,subst_gate,subst_digit,subst_siteWeight,subst_left]
  rw [← GaussianRationalFubini.row_body_at]
  exact (observation_at _ _ _ _ _).eqTrans ((GaussianRationalFubini.row_entry _ _ _ _).eqTrans
    (site_term _ _ _ _ _ _ _ _ _ _)).eqSymm

#print axioms site

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.MinorMoment
