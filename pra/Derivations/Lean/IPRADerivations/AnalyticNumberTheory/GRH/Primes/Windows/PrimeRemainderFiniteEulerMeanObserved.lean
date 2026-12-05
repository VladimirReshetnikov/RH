import IPRADerivations.AnalyticNumberTheory.GRH.Primes.Windows.PrimeRemainderFiniteEulerMeanLiteral

/-! Compare the actual normalized original signed sample with its
strict-right Euler mean, via the literal switched finite projection. -/

set_option autoImplicit false
set_option maxHeartbeats 710000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.PrimeRemainderFiniteEulerMeanObserved

open_ipra
open LeanProofs.IPRA.Analysis
open GaussianCoefficientNameBounds (unit unit_positive)
open GammaEulerConstantName (mesh)
open GaussianHarmonicLogarithmName (clock)
open GaussianRationalDistanceOrder (distance_radius_mono distance_symmetric distance_triangle_same)
open GaussianRationalMetric (distanceBounded)
open GaussianRootAdequacySchedule (binary_power_budget)
open GaussianRootSchedule (binaryLength binary_length_correct)
open GeneratedExponentTables (count)
open PrimeRemainderCenterName (source)
open PrimeRemainderDirectTwistedPrefix (activeCutoff directProjection direct_sampled_prefix errorNumerator phaseClock)
open PrimeRemainderEulerMeanRows (strictRightEulerMean)
open PrimeRemainderFiniteEulerMeanAlignment (floors originals)
open PrimeRemainderFiniteEulerMeanLiteral (literal_projection_against_named_mean)
open PrimeRemainderFiniteEulerMeanSchedule (meanPrecision)
open PrimeRemainderHarmonicBound (SmoothingData)
open PrimeRemainderNormalizedEulerProjection (normalizedSample)
open PrimeRemainderObservedEntryFold (Observation)
open PrincipalRightVaryingMomentName (nameF input)
open SignedGammaWindowSelection.Grid (scalarAt)

variable {n : ℕ} {Γ : List (Fm PTm n)}

/-- Enough phase precision to compare the actual normalized fold with
its direct switched Euler projection. -/
def projectionPhase (o : Observation) (smoothing : SmoothingData) (r x : PTm n) : PTm n :=
  let X := activeCutoff o x
  let B := binaryLength X
  let A := errorNumerator X B (scalarAt o.order x)
  phaseClock (scalarAt smoothing.modulus x) (scalarAt smoothing.twist x) (r+binaryLength A)

/-- The actual normalized zeroth observation and its complete named
strict-right mean agree within a requested dyadic error at common
original cutoff and clocks. -/
theorem normalized_sample_against_named_mean (o : Observation) (smoothing : SmoothingData)
    (r x b floor p t : PTm n) (hb : Γ ⊢[PRAAx] le one b)
    (hS : Γ ⊢[PRAAx] le one (scalarAt o.grid.denominator x))
    (hH : Γ ⊢[PRAAx] le one (scalarAt o.length x))
    (hN : Γ ⊢[PRAAx] le (activeCutoff o x) (scalarAt smoothing.cutoff x))
    (hM : Γ ⊢[PRAAx] scalarAt smoothing.mesh x ≐ mesh (clock (scalarAt o.logarithmClock x)))
    (hL : Γ ⊢[PRAAx] le (scalarAt smoothing.mesh x*scalarAt smoothing.cutoff x) (scalarAt smoothing.horizon x))
    (hPhase : Γ ⊢[PRAAx] le (projectionPhase o smoothing (succ r) x) (p+num 552)) :
    let q := scalarAt smoothing.modulus x
    let d := scalarAt smoothing.twist x
    let X := activeCutoff o x
    let s := meanPrecision (succ r) q d b
    (Γ ⊢[PRAAx] source q d) →
    (Γ ⊢[PRAAx] originals o x b X floor p) →
    (Γ ⊢[PRAAx] floors b X floor p s t) →
    let E := ap2 nameF t (input q (succ b) b zero zero b zero)
    (Γ ⊢[PRAAx] distanceBounded (normalizedSample o smoothing x) (strictRightEulerMean s q d b one E) one (unit r)) := by
  intro q d X s hs ha hf E
  let u := succ r
  let c := p+num 552
  let B := binaryLength X
  let A := errorNumerator X B (scalarAt o.order x)
  let v := u+binaryLength A
  let P := directProjection o smoothing x c
  let N := normalizedSample o smoothing x
  have phaseLeft := le_trans (le_add_right _ _) hPhase
  have phaseRight := le_trans (le_add_left _ _) hPhase
  have raw := direct_sampled_prefix o smoothing x c v B hS hH hN hM hL (binary_length_correct X).andE₁
    hs.andE₁ hs.andE₂.andE₁ hs.andE₂.andE₂.andE₁ hs.andE₂.andE₂.andE₂ phaseLeft phaseRight
  have pay : Γ ⊢[PRAAx] le (A*unit u) (one*unit v) :=
    le_congr (.eqRefl _) (one_mul _).eqSymm (binary_power_budget A u)
  have close : Γ ⊢[PRAAx] distanceBounded N P one (unit u) := distance_symmetric _ _ _ _ (unit_positive u)
    (distance_radius_mono _ _ _ _ _ _ (unit_positive v) (unit_positive u) pay raw)
  have named := literal_projection_against_named_mean o smoothing u x b floor p t hb hs ha hf
  have halves := distance_triangle_same _ _ _ _ _ _ (unit_positive u) close named
  have budget : Γ ⊢[PRAAx] (one+one)*unit r ≐ one*unit u :=
    (congrMul (succ_eq_add_one one).eqSymm (.eqRefl _)).eqTrans
      ((mul_comm _ _).eqTrans ((pw_succ two r).eqSymm.eqTrans (one_mul _).eqSymm))
  exact distance_radius_mono _ _ _ _ _ _ (unit_positive u) (unit_positive r)
    (le_congr budget.eqSymm (.eqRefl _) (le_refl _)) halves

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.PrimeRemainderFiniteEulerMeanObserved
