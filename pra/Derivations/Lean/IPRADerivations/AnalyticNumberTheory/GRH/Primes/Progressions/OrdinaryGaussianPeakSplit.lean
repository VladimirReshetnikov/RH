import IPRADerivations.AnalyticNumberTheory.GRH.Primes.Progressions.OrdinaryGaussianCluster
import IPRADerivations.AnalyticNumberTheory.GRH.Primes.Progressions.OrdinaryGaussianPeakFar
import IPRADerivations.AnalyticNumberTheory.GRH.Primes.Progressions.OrdinaryGaussianPeakPhase

/-! Use two successive radii for the same list of folded zeros.
On the wider window each term either loses in rate or has a
controlled phase difference at the finer scale. -/

set_option autoImplicit false
set_option maxHeartbeats 425000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.OrdinaryGaussianRates

open_ipra exports
open LeanProofs.IPRA.Probability.Variance (ad)

variable {n : ℕ} {Γ : List (Fm PTm n)}

theorem cluster_split (X Y R : PTm 2) (C D H V W k p q i m : PTm n)
    (h : Γ ⊢[PRAAx] Annulus.increasing R (succ k) q)
    (hi : Γ ⊢[PRAAx] le i k) (hm : Γ ⊢[PRAAx] le one m)
    (hw : Γ ⊢[PRAAx] le W (two*V)) :
    let a := peak X Y C D k p
    let x := inst2 X a p
    let y := inst2 Y a p
    let u := inst2 X i p
    let v := inst2 Y i p
    let j := cluster X Y R C D k p q
    let r := inst2 R j q
    (Γ ⊢[PRAAx] le x (two*D)) → (Γ ⊢[PRAAx] le u (two*D)) →
    (Γ ⊢[PRAAx] le y (H*D)) →
    (Γ ⊢[PRAAx] nearPeak C D r V W x) →
    (Γ ⊢[PRAAx] le (heightCost C*m*m) (inst2 R (succ j) q)) →
    (Γ ⊢[PRAAx] rateGap C D r V W x y u v ⋎
      ((closePair D m x u ⋏ closePair D m y v) ⋏ phaseClose C D H V W m x y u v)) := by
  intro a x y u v j r hx hu hy near fit
  have lead := peak_leads X Y C D k p i hi
  have gap := (cluster_at X Y R C D k p q i h hi).andE₂
  unfold Annulus.outside at gap
  ipra_cases gap as [far,small] with [hx,hu,hy,near,fit,lead,hm,hw]
  · exact .orI₁ (loss_gap _ _ _ _ _ _ _ _ _ lead near far)
  · have close := near_pair _ _ _ _ _ _ _ _ hm fit hx hu lead (le_of_lt small)
    exact .orI₂ (.andI close (near_phase _ _ _ _ _ _ _ _ _ _ hw hy hu close))

#print axioms cluster_split

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.OrdinaryGaussianRates
