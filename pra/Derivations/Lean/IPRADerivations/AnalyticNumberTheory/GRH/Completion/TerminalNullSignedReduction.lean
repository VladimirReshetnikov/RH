import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullTupleClearedEstimate

/-! Compute the exact signed sum first and use the scalar and the residue
map once. Each input term may already have been reduced. -/

set_option autoImplicit false
set_option maxHeartbeats 1650000
set_option maxRecDepth 7000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry)
open LeanProofs.IPRA.Foundations.SequenceComposition (entry_congr)
open HeckeColengthResidueSums (weightedVector subst_weightedVector weighted_vector_at weightedCoordinate
  coordinateBody coordinate_body_at)
open RationalSupMetric (numeratorOf subst_numeratorOf)
open Primes (prime)

variable {n : ℕ} {Γ : List (Fm PTm n)}

private theorem combine (c u a b e f : PTm n) :
    Γ ⊢[PRAAx] c*(a+u*b) + c*(e+u*f) ≐ c*((a+e)+u*(b+f)) := by ipra_ring

theorem signed_sum_reduction (f : PTm 2) (b : ZB) (q c N x y : PTm n)
    (hq : Γ ⊢[PRAAx] le one q)
    (terms : Γ ⊢[PRAAx] Fm.all (lt (var 0) (Syn.shift N) ⟶
      rem (inst2 f (var 0) (Syn.shift x)) (Syn.shift q) ≐
      rem (signedWeight (Syn.shift q) (Syn.shift c) (b.val (var 0) (Syn.shift y))) (Syn.shift q))) :
    Γ ⊢[PRAAx] rem (ap2 (sumF f) N x) q ≐ rem (signedWeight q c (b.sum N y)) q := by
  unfold signedWeight ZB.sum
  ipra_induct_upto N
  · ipra_rw [sum_zero,sum_zero,sum_zero]
    exact congrAp2 remF (by ipra_ring) (.eqRefl _)
  · ipra_step [ih,hi] with [hq]
    have now := terms.allOpen.wk.wk.impE hi
    unfold signedWeight ZB.val at now
    ipra_rw [sum_succ',sum_succ',sum_succ']
    refine (rem_add_congr (Common.pos_of_one_le hq) ih now).eqTrans ?_
    exact congrAp2 remF (combine _ _ _ _ _ _) (.eqRefl _)

#print axioms signed_sum_reduction

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame
