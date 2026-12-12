import IPRADerivations.AnalyticNumberTheory.GRH.Primes.Progressions.OrdinaryGaussianPeak
import IPRADerivations.Analysis.Optimization.RationalArgmin

/-! Compute the peak on a finite nonempty list. The signed score
is minimized after negation, so no bounds on the ordinates enter
the computation. The same index works for every requested radius. -/

set_option autoImplicit false
set_option maxHeartbeats 350000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.OrdinaryGaussianRates

open_ipra exports
open LeanProofs.IPRA.Probability.Variance (ad)
open LeanProofs.IPRA.Analysis
open RationalSupMetric (numeratorOf denominatorOf)
open RationalArgmin (left rationalLE rationalLE_congr value selected selected_minimal selected_spec
  subst_selected)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def negativeScore (C D x y : PTm n) :=
  pairT (pairT (y*y) (score C D x zero+x*x)) zero

ipra_subst score [ad]
ipra_subst negativeScore

def peakBody (X Y : PTm 2) : PTm 2 :=
  let z := var 1
  negativeScore (fstT z) (fstT (sndT z))
    (inst2 X (var 0) (sndT (sndT z))) (inst2 Y (var 0) (sndT (sndT z)))

def peak (X Y : PTm 2) (C D k p : PTm n) :=
  selected (PTm.toPR (peakBody X Y)) k (pairT C (pairT D p))

ipra_subst peak [subst_selected]

theorem peak_le (X Y : PTm 2) (C D k p : PTm n) :
    Γ ⊢[PRAAx] le (peak X Y C D k p) k := selected_spec _ _ _

private theorem peak_at (X Y : PTm 2) (C D i p : PTm n) :
    Γ ⊢[PRAAx] value (PTm.toPR (peakBody X Y)) i (pairT C (pairT D p)) ≐
      negativeScore C D (inst2 X i p) (inst2 Y i p) := by
  refine (toPR_eq (Γ := Γ) (peakBody X Y) ![i,pairT C (pairT D p)]).eqTrans ?_
  change Γ ⊢[PRAAx] inst2 (peakBody X Y) i (pairT C (pairT D p)) ≐ _
  ipra_eval [peakBody]
  have e := (congrSndT (snd_pair (Γ := Γ) C (pairT D p))).eqTrans (snd_pair D p)
  change Γ ⊢[PRAAx] negativeScore C D (inst2 X i _) (inst2 Y i _) ≐ _
  ipra_rw [e] using [subst_negativeScore]

private theorem read_score (C D x y u v : PTm n)
    (h : Γ ⊢[PRAAx] rationalLE (negativeScore C D x y) (negativeScore C D u v)) :
    Γ ⊢[PRAAx] leads C D x y u v := by
  unfold rationalLE left numeratorOf denominatorOf negativeScore at h
  dsimp only at h
  repeat ipra_rw [fst_pair] at h
  repeat ipra_rw [snd_pair] at h
  unfold leads score
  unfold score at h
  ipra_le sl h

theorem peak_leads (X Y : PTm 2) (C D k p i : PTm n) (hi : Γ ⊢[PRAAx] le i k) :
    let j := peak X Y C D k p
    Γ ⊢[PRAAx] leads C D (inst2 X j p) (inst2 Y j p) (inst2 X i p) (inst2 Y i p) := by
  intro j
  exact read_score _ _ _ _ _ _ (rationalLE_congr (peak_at X Y C D j p) (peak_at X Y C D i p)
    (selected_minimal _ k i _ hi))

#print axioms peak_le
#print axioms peak_leads

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.OrdinaryGaussianRates
