import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TwistThetaRetainedCompactSchedule
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TwistThetaRetainedPoisson

/-! The native Poisson interval supplies the actual pair of detector
observations for every inducing character, including both parities. -/

set_option autoImplicit false

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TwistThetaRetainedCompactPoisson

open_ipra
open LeanProofs.IPRA.Analysis
open GaussianRationalHorner (positive_product)
open GeneratedExponentTables (count)
open RetainedPrimitivePacket (conductor selected_induces)
open TwistThetaPanelSchedule (precision)
open TwistThetaReciprocalDetectorClock (normClock)
open TwistThetaRetainedCompactSchedule (cofinal comparison stored detectorBits stored_of_comparison)
open TwistThetaRetainedPointwisePoisson (denominator_positive)
open TwistThetaRetainedPoisson (on_interval)
open TwistThetaTruncationGrid (coefficientCutoff)

variable {n : ℕ} {Γ : List (Fm PTm n)}

theorem on_chart (Q o s d T z Y C p : PTm n)
    (hQ : Γ ⊢[PRAAx] le one Q) (ho : Γ ⊢[PRAAx] lt o (count Q))
    (hp : Γ ⊢[PRAAx] Primes.prime d) (odd : Γ ⊢[PRAAx] par d ≐ one)
    (class7 : Γ ⊢[PRAAx] rem d (num 8) ≐ num 7)
    (cop : Γ ⊢[PRAAx] gcd (conductor Q o) d ≐ one) (hT : Γ ⊢[PRAAx] le one T) :
    Γ ⊢[PRAAx] comparison Q o s d (conductor Q o*d) T z Y C p := by
  unfold comparison cofinal
  exact on_interval Q o s d _ _ z _ _ _ _ (Common.pos_of_one_le hQ) ho hp odd class7 cop
    (denominator_positive _ T _ hT (by ipra_pos))

/-- Both cutoffs and Gaussian clocks are those of the stored chart.
There is no remaining Fourier or reciprocity premise. -/
theorem stored_poisson (Q o s d T z Y C p : PTm n)
    (hQ : Γ ⊢[PRAAx] le one Q) (ho : Γ ⊢[PRAAx] lt o (count Q))
    (hp : Γ ⊢[PRAAx] Primes.prime (succ d)) (odd : Γ ⊢[PRAAx] par (succ d) ≐ one)
    (class7 : Γ ⊢[PRAAx] rem (succ d) (num 8) ≐ num 7)
    (cop : Γ ⊢[PRAAx] gcd (conductor Q o) (succ d) ≐ one)
    (large : Γ ⊢[PRAAx] le (num 128) T) (size : Γ ⊢[PRAAx] le (conductor Q o*succ d) (T*T))
    (detector : Γ ⊢[PRAAx] le (detectorBits T) s)
    (paid : Γ ⊢[PRAAx] le (precision (coefficientCutoff T) (normClock T (num 64))) p) :
    Γ ⊢[PRAAx] stored Q o s d (conductor Q o*succ d) T z Y C p := by
  have hq := Common.pos_of_one_le hQ
  have hP := positive_product _ _ (selected_induces Q o hq ho).andE₁ (Common.one_le_succ d)
  exact stored_of_comparison Q o s d (conductor Q o*succ d) T z Y C p hq ho large hP size detector paid
    (on_chart Q o s (succ d) T z Y C p hQ ho hp odd class7 cop (le_trans (by ipra_le!) large))

#print axioms on_chart
#print axioms stored_poisson

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TwistThetaRetainedCompactPoisson
