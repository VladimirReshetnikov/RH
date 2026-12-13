import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullRowChange
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullPivotEstimate
import IPRADerivations.Core.SumTactics

/-! If every weighted contribution to one coordinate vanishes modulo the common precision, that coordinate is zero. The unreduced weight and entry may both be nonzero. -/

set_option autoImplicit false
set_option maxHeartbeats 1360000
set_option maxRecDepth 7000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.ConciseIPRA
open LeanProofs.IPRA.Foundations.ModelCompleteness (PRAModel)
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry)
open LeanProofs.IPRA.Foundations.SequenceComposition (entry_congr)
open TerminalModelGuard (theory maximal)
open TerminalModelInstances (all_iff)
open TerminalModelNumerals (Generated)
open TerminalContext (Uses close)
open TerminalRateAccount (prepend item)
open HeckeColengthResidueSums (weightedVector weighted_vector_at coordinateBody coordinate_body_at)
open HeckeColengthPackedMinor (width)
open Primes (prime)
open Valuation (val)
open LeanProofs.IPRA.Foundations.GapDecision (zabs)
open TerminalJetExponential (scales)
open RationalSupMetric (numeratorOf denominatorOf)
open RationalPrimeValuation (nonzero)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def weightedContribution (w f : PTm 2) (q x l i : PTm n) :=
  rem (inst2 w i x * entry (inst2 f i x) l) q
ipra_subst weightedContribution

theorem weighted_zero (w f : PTm 2) (q F N x l : PTm n)
    (hq : Γ ⊢[PRAAx] le one q) (hl : Γ ⊢[PRAAx] lt l F)
    (hz : Γ ⊢[PRAAx] .all (lt (var 0) (Syn.shift N) ⟶
      weightedContribution w f (Syn.shift q) (Syn.shift x) (Syn.shift l) (var 0) ≐ zero)) :
    Γ ⊢[PRAAx] entry (weightedVector w f q F N x) l ≐ zero := by
  refine (weighted_vector_at w f _ _ _ _ _ hl).eqTrans ?_
  have triv : Γ ⊢[PRAAx] ap2 (sumF zero) N zero ≐ zero := by
    apply sum_zero_of_bounded
    ipra_enter [_hi]
    rw [SumTactics.inst2_zero]
    exact .eqRefl zero
  refine .eqTrans ?_ ((congrAp2 remF triv (.eqRefl q)).eqTrans (rem_zero _))
  apply rem_sum_congr (coordinateBody w f) zero _ _ _ (Common.pos_of_one_le hq)
  ipra_enter [hi]
  rw [SumTactics.inst2_zero]
  exact (congrAp2 remF (coordinate_body_at w f _ _ _) (.eqRefl _)).eqTrans
    ((hz.allOpen.wk.impE hi).eqTrans (rem_zero _).eqSymm)

#print axioms weighted_zero

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame
