import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullMinorLiftEntries
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullMinorLiftCoordinate

/-! Interpolate one site of one coordinate word at all grid points. -/

set_option autoImplicit false
set_option maxHeartbeats 450000
set_option maxRecDepth 7200

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.MinorLift

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry sequence subst_sequence sequence_decode)
open LeanProofs.IPRA.Foundations.SequenceComposition (entry_congr)
open LeanProofs.IPRA.Foundations.RuntimePermutationWords (digit subst_digit)
open GaussianRationalFubini (row row_entry row_sum_at)
open MinorSite (subst_polynomial)
open private contributionBody from
  IPRADerivations.AnalyticNumberTheory.GRH.Terminal.Filling.TerminalFillingPaddedCoefficients

variable {n : ℕ} {Γ : List (Fm PTm n)}

theorem combined_term (p J c F w U D B v s u : PTm n) :
    Γ ⊢[PRAAx] inst3 combinedBody s u (data p J c F w U D B v) ≐
      term (siteWeight p J c s) (digit F w s) U (MinorSite.polynomial D s (digit B v s)) u :=
  (combined_at _ _ _ _).eqTrans
    (GaussianRationalSyntheticDivision.qmul_congr (scalar_at _ _ _ _ _ _ _ _) (value_at _ _ _ _ _))

theorem grid_read (p J c F w U D B v s : PTm n)
    (hd : Γ ⊢[PRAAx] le (MinorSite.degree D s (digit B v s)) U)
    (hl : Γ ⊢[PRAAx] le (quo (digit F w s) (siteWeight p J c s)) U) :
    Γ ⊢[PRAAx] spaced (siteWeight p J c s) (digit F w s) (MinorSite.polynomial D s (digit B v s))
      (MinorSite.degree D s (digit B v s)) ≐
        GaussianRationalFubini.row combinedBody s (succ U) (data p J c F w U D B v) := by
  refine (interpolate (siteWeight p J c s) (digit F w s) U
    (retainedFilling (tupleFamily D s) (digit B v s)) (MinorSite.radix D s) (MinorSite.count D s) hd hl).eqTrans ?_
  refine GaussianRationalFiniteSum.sum_congr_bounded _ (GaussianRationalFubini.rowBody combinedBody)
    (succ U) (pairT (gate (siteWeight p J c s) (digit F w s)) (pairT
      (MinorSite.polynomial D s (digit B v s)) (pairT U (quo (digit F w s) (siteWeight p J c s)))))
    (pairT s (data p J c F w U D B v)) ?_
  ipra_enter [_hu] using [subst_gate,subst_digit,subst_siteWeight,subst_pairT,subst_data,
    MinorSite.subst_polynomial]
  rw [← GaussianRationalFubini.row_body_at]
  exact (term_at _ _ _ _ _).eqTrans ((row_entry _ _ _ _).eqTrans
    (combined_term _ _ _ _ _ _ _ _ _ _ _)).eqSymm

#print axioms combined_term
#print axioms grid_read

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.MinorLift
