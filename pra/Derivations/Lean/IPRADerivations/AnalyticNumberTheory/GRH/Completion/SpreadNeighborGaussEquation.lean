import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadNeighborGaussBox
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadNeighborGaussPolar

/-! Read the local quadratic phase on the actual list of trace
residuals used by the finite shell detector. In particular the
targets enter with a minus sign, and the frequency weight is the
corresponding base-q digit of the dual word. -/

set_option autoImplicit false
set_option maxHeartbeats 150000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadNeighborSeries

open_ipra
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry)
open LeanProofs.IPRA.Foundations.RuntimePermutationWords (digit subst_digit)
open SpreadNeighborBox (frequencies subst_frequencies frequency_at channel)
variable {n : ℕ} {Γ : List (Fm PTm n)}

def combineBody : PTm 2 :=
  digit (fstT (var 1)) (fstT (sndT (var 1))) (var 0) *
    entry (sndT (sndT (var 1))) (var 0)

def combine (q r f u : PTm n) := ap2 (sumF combineBody) f (pairT q (pairT r u))

ipra_subst combine

theorem combine_at (q r u j : PTm n) :
    Γ ⊢[PRAAx] inst2 combineBody j (pairT q (pairT r u)) ≐ digit q r j * entry u j := by
  ipra_eval [combineBody,subst_digit,subst_entry]

private theorem combine_sums (F G H : PTm 2) (q m x y z : PTm n) (hq : Γ ⊢[PRAAx] le two q)
    (h : Γ ⊢[PRAAx] Fm.all (lt (var 0) (Syn.shift m) ⟶
      (rem (inst2 F (var 0) (Syn.shift x)) (Syn.shift q) ≐
        rem (inst2 G (var 0) (Syn.shift y)+inst2 H (var 0) (Syn.shift z)) (Syn.shift q)))) :
    Γ ⊢[PRAAx] rem (ap2 (sumF F) m x) q ≐ rem (ap2 (sumF G) m y+ap2 (sumF H) m z) q := by
  ipra_binduct_upto m
  · ipra_rw* [sum_zero,zero_add]
  · ipra_step [ih,hi] with [hq]
    ipra_rw* [sum_succ']
    refine (rem_add_congr (Common.pos_of_two_le hq) ih (h.allOpen.wk2.impE hi)).eqTrans
      (congrAp2 remF ?_ (.eqRefl _))
    unfold Syn.shift
    ipra_ring

theorem at_shell (T V : PTm 2) (q d f R r w x : PTm n) (hq : Γ ⊢[PRAAx] le two q) :
    Γ ⊢[PRAAx] rem (combine q r f (frequencies T V f d R q w x)) q ≐
      rem (phase T V q d f r (reduce q d R w) x) q := by
  refine combine_sums combineBody (traceBody T) (constantBody V) _ _ _ _ _ hq ?_
  ipra_enter [hj] with [hq] using [subst_bundle,subst_frequencies,subst_reduce]
  refine (congrAp2 remF ((combine_at _ _ _ _).eqTrans
    (congrMul (.eqRefl _) (frequency_at T V _ _ _ _ _ hj))) (.eqRefl _)).eqTrans (Prf.eqTrans ?_
    (congrAp2 remF (congrAdd (trace_at T _ _ _ _ _ _ _) (constant_at V _ _ _ _))
      (.eqRefl _)).eqSymm)
  unfold channel
  refine (rem_mul_congr (Common.pos_of_two_le hq) (.eqRefl _)
    (rem_add_congr (Common.pos_of_two_le hq) (pairing_box _ _ _ _ _ hq).eqSymm
      (.eqRefl _))).eqTrans (congrAp2 remF ?_ (.eqRefl _))
  ipra_ring

#print axioms at_shell

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadNeighborSeries
