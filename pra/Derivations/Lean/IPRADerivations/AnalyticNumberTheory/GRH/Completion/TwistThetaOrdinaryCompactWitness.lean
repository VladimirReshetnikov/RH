import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TwistThetaOrdinaryPoissonInterval
import IPRADerivations.AnalyticNumberTheory.GRH.Primes.Progressions.OrdinaryInvolutionReportChoice

/-! The compact comparison witness for the ordinary report has two
fixed, explicitly paid cutoff extensions and two fixed native clocks.
Only the pointwise Fourier computations may vary over the interval. -/

set_option autoImplicit false

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TwistThetaOrdinaryCompactWitness

open_ipra
open OrdinaryInvolutionReportChoice (compactWitness)
open TwistThetaDetectorGrid (meshFactor)
open TwistThetaOrdinaryAbelSchedule (head_chart_guards)
open TwistThetaOrdinaryCompactPoisson (comparisonDenominator)
open TwistThetaOrdinaryObservationStability (cutoff clock)
open TwistThetaOrdinaryPointwisePoisson (reserve)
open TwistThetaOrdinaryPoissonInterval (interval poisson_rows)
open TwistThetaOrdinaryReportNet (paidCompact subst_paidCompact)
open TwistThetaOrdinaryUniformRight (uniformSchedule)
open TwistThetaPanelSchedule (precision)
open TwistThetaReciprocalDetectorClock (normClock)
open TwistThetaStripNormalizationSchedule (stripHeight)
open TwistThetaTruncationGrid (coefficientCutoff)
open TwistThetaWidthRefinedScores (widthPrecision)

variable {n : ℕ} {Γ : List (Fm PTm n)}

private theorem pack (d q k V z H p r a b : PTm n)
    (paid : Γ ⊢[PRAAx] paidCompact d q k V z H p r a b) :
    Γ ⊢[PRAAx] compactWitness d q k V z H := by
  refine .exI (pairT (pairT p r) (pairT a b)) ?_
  simp only [subst_paidCompact, Syn.subst_inst_shift, subst_fstT, subst_sndT, Syn.subst_var, Syn.inst_zero]
  ipra_transport paid using [subst_paidCompact] <;> ipra_pair_simp

set_option maxHeartbeats 900000 in
/-- Compute the exact observation floors before using the comparison
at any time. The high clock pays both of the detector's original demands. -/
theorem of_interval (negative : Bool) (d q k V z H : PTm n)
    (prime : Γ ⊢[PRAAx] Primes.prime (succ d)) (odd : Γ ⊢[PRAAx] par (succ d) ≐ one)
    (base : Γ ⊢[PRAAx] le one (q*V)) (conductor : Γ ⊢[PRAAx] le (succ d) (pw (q*V) (two*k))) :
    let P := succ d
    let X := q*V
    let T := pw X k
    let J := uniformSchedule T z (stripHeight X k H) (X*X+num 3)
    let R := num 4*(two*num 64)
    let E := reserve T R
    let D := comparisonDenominator P T (two*R)
    let N := J.columns+cutoff (num 16*P) E
    let S := coefficientCutoff T+cutoff P E
    let p := J.rowClock+clock (num 16*P) E N
    let r := widthPrecision q k V+precision (coefficientCutoff T) (normClock T (num 64))+clock P E S
    (Γ ⊢[PRAAx] interval negative P J.timeDenominator D z N S p r) →
    (Γ ⊢[PRAAx] compactWitness d q k V z H) := by
  intro P X T J R E D N S p r comparisons
  let A := quo J.timeDenominator (num 16*P)
  let I := pred (meshFactor T (coefficientCutoff T)*J.detectorRefinement)
  have hT : Γ ⊢[PRAAx] le one T := pw_one_le base k
  have fits : Γ ⊢[PRAAx] le P (T*T) := le_congr (.eqRefl _) (by unfold T X; ipra_pow_eq) conductor
  ipra_rcases head_chart_guards P T z (stripHeight X k H) (X*X+num 3)
    (Common.one_le_succ d) hT fits as ⟨hV, _, _, _, short, hA, seam, _⟩
  have rows := (poisson_rows negative d J.timeDenominator T R z A I N S p r
    prime odd hV hT (by ipra_pos using [R]) hA short seam)
    (le_add_left _ _) (le_add_left _ _) (le_add_left _ _) (le_add_left _ _) comparisons
  apply pack d q k V z H p r (cutoff (num 16*P) E) (cutoff P E)
  exact .andI (le_trans (le_add_right _ _) (le_add_right _ _))
    (.andI (le_trans (le_add_left _ _) (le_add_right _ _)) (.andI (le_add_right _ _) rows))

#print axioms of_interval

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TwistThetaOrdinaryCompactWitness
