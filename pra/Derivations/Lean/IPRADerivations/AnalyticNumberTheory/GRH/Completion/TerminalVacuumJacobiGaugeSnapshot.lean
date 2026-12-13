import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalVacuumJacobiGaugeSamples
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalVacuumJacobiObservationRate
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalVacuumJacobiScaleComparison

/-! Independently refined clocks of the original damped Fourier rows
agree at an explicit rate on a common finite set of modes. -/

set_option autoImplicit false

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalVacuumJacobiGaugeSnapshot

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.DiophantineNumberTheory.SignedEuclidean (remainder remainder_range)
open CharacterRootObservation (rootSample)
open CharacterRootPhaseCutoffs (phasePrecisionFloor productBudget rootSample_precision_distance)
open CharacterRootWrappedProduct (root_sample_bounded)
open GaussianCoefficientNameBounds (unit unit_positive)
open GaussianEulerDecayGlobalIncrement (observation_bound)
open GaussianEulerDecayMesh (observation)
open GaussianEulerIntegrandName (decayF decayData decayPoint)
open GaussianExponentialReference (unit_monotone)
open GaussianGammaCanonicalExponent (constantF constant_regular)
open GaussianNameArithmetic (product_distance)
open GaussianNameEquivalence (point_at)
open GaussianRationalDistanceOrder (distance_congr distance_radius_mono distance_symmetric distance_triangle_same distance_two_errors)
open GaussianRationalMetric (bounded distanceBounded)
open GaussianRationalReciprocal (bounded_product_one_right)
open TerminalVacuumJacobiCoefficient (numerator denominator coefficient_range)
open LeanProofs.IPRA.Foundations.GapDecision (zabs)
open GaussianRationalHorner (qmul)
open TerminalVacuumJacobiGaugeCoordinates (holomorphicIndex radialSquare radialCorrection phaseCorrection)
open TerminalVacuumJacobiGaugeSamples (gauge holomorphicSample rotation denominator_positive)
open TerminalVacuumJacobiScaleComparison (rate decay_at_snapshots)
open TerminalVacuumJacobiSummand (phaseOrder order_positive)

variable {n : ℕ} {Γ : List (Fm PTm n)}
local notation "𝔞" t:max => Groth.ι (Q.mk Γ t)
local notation "C" => pw (num 3) (num 8)

def sampleBudget (S d : PTm n) := C*(num 16*(d+num 4)*S+num 16)+two*productBudget

ipra_subst sampleBudget [pw, productBudget]

private theorem decay_later (q q' t A D : PTm n)
    (hq : Γ ⊢[PRAAx] le t q) (hq' : Γ ⊢[PRAAx] le t q') :
    Γ ⊢[PRAAx] distanceBounded (observation A D q) (observation A D q') two (unit t) := by
  let z := decayPoint A D
  have regular := GaussianRadiusExponentialName.name_regular (Γ := Γ) constantF _ z
    (GaussianGammaFiniteApproximantName.exponential_input constantF z (constant_regular _))
  exact distance_two_errors _ _ _ _ _ (unit_positive q) (unit_positive q') (unit_positive t)
    (unit_monotone hq) (unit_monotone hq') (point_at decayF (decayData A D) q q' regular)

private theorem decay_snapshot (q R S T d r s x t : PTm n)
    (hR : Γ ⊢[PRAAx] le one R) (hd : Γ ⊢[PRAAx] le (num 5) d)
    (hS : Γ ⊢[PRAAx] le S T) (hr : Γ ⊢[PRAAx] le t r) (hs : Γ ⊢[PRAAx] le t s)
    (hq : Γ ⊢[PRAAx] le t q) :
    Γ ⊢[PRAAx] distanceBounded
      (observation (numerator d r*S) (denominator r*R) q)
      (observation (numerator d s*S) (denominator s*R) q)
      (num 16*(d+num 4)*T+num 14) (unit t) := by
  let U := unit r
  let V := unit s
  let W := unit q
  let H := unit t
  have hU : Γ ⊢[PRAAx] le H U := unit_monotone hr
  have hV : Γ ⊢[PRAAx] le H V := unit_monotone hs
  have hW : Γ ⊢[PRAAx] le H W := unit_monotone hq
  have left : Γ ⊢[PRAAx] le (H*V) (U*V) := mul_le_mul_right _ hU
  have right : Γ ⊢[PRAAx] le (H*U) (U*V) := le_congr (mul_comm U H) (.eqRefl _) (mul_le_mul_left U hV)
  have pay : Γ ⊢[PRAAx] le
      ((num 8*(rate d r s*S)*W+num 14*(U*V))*H) ((num 16*(d+num 4)*T+num 14)*((U*V)*W)) := by
    change Γ ⊢[PRAAx] le ((num 8*((((U+V)*d+num 4*(U+V))*S))*W+num 14*(U*V))*H)
      ((num 16*(d+num 4)*T+num 14)*((U*V)*W))
    ipra_le 8*(𝔞 d+4)*𝔞 S*𝔞 W*(sl left+sl right)+
      16*(𝔞 d+4)*𝔞 U*𝔞 V*𝔞 W*sl hS+14*𝔞 U*𝔞 V*sl hW
  have hD := Common.one_le_mul _ _ (Common.one_le_mul _ _ (unit_positive (Γ := Γ) r) (unit_positive s))
    (unit_positive q)
  exact distance_radius_mono _ _ _ _ _ _ hD (unit_positive t) pay
    (decay_at_snapshots q S R d r s x hR hd)

/-- The CM exponential at a fixed nonnegative radial argument permits
independent coefficient snapshots and independent observation clocks. -/
theorem decay_close (q q' R S T d r s t : PTm n)
    (hR : Γ ⊢[PRAAx] le one R) (hd : Γ ⊢[PRAAx] le (num 5) d)
    (hS : Γ ⊢[PRAAx] le S T) (hr : Γ ⊢[PRAAx] le t r) (hs : Γ ⊢[PRAAx] le t s)
    (hq : Γ ⊢[PRAAx] le t q) (hq' : Γ ⊢[PRAAx] le t q') :
    Γ ⊢[PRAAx] distanceBounded
      (observation (numerator d r*S) (denominator r*R) q)
      (observation (numerator d s*S) (denominator s*R) q')
      (num 16*(d+num 4)*T+num 16) (unit t) := by
  have snap := decay_snapshot q R S T d r s zero t hR hd hS hr hs hq
  have later := decay_later q q' t (numerator d s*S) (denominator s*R) hq hq'
  exact distance_congr (.eqRefl _) (.eqRefl _) (by ipra_ring) (.eqRefl _)
    (distance_triangle_same _ _ _ _ _ _ (unit_positive t) snap later)

private theorem phase_later (p p' O r t : PTm n)
    (hO : Γ ⊢[PRAAx] le one O) (hR : Γ ⊢[PRAAx] le r O)
    (hp : Γ ⊢[PRAAx] le (phasePrecisionFloor t) p) (hp' : Γ ⊢[PRAAx] le (phasePrecisionFloor t) p') :
    Γ ⊢[PRAAx] distanceBounded (rootSample p O r) (rootSample p' O r) productBudget (unit t) :=
  .orE (le_total p p')
    (distance_symmetric _ _ _ _ (unit_positive t) (rootSample_precision_distance p p' O r t hO.wk hR.wk hp.wk Prf.hyp0))
    (rootSample_precision_distance p' p O r t hO.wk hR.wk hp'.wk Prf.hyp0)

/-- The literal Gaussian coefficient and rotation can have
independently refined snapshots at the same rational chart argument. -/
private theorem rotated_close (p p' q q' N d r s R T x t : PTm n) (i : ZT n)
    (hN : Γ ⊢[PRAAx] le one N) (hd : Γ ⊢[PRAAx] le (num 5) d)
    (hT : Γ ⊢[PRAAx] le R T)
    (hr : Γ ⊢[PRAAx] le t r) (hs : Γ ⊢[PRAAx] le t s)
    (hq : Γ ⊢[PRAAx] le t q) (hq' : Γ ⊢[PRAAx] le t q')
    (hp : Γ ⊢[PRAAx] le (phasePrecisionFloor t) p) (hp' : Γ ⊢[PRAAx] le (phasePrecisionFloor t) p') :
    Γ ⊢[PRAAx] distanceBounded
      (qmul (observation (numerator d r*R) (TerminalVacuumJacobiGaugeSamples.denominator N (TerminalVacuumJacobiCoefficient.denominator r)) q) (rotation p N i))
      (qmul (observation (numerator d s*R) (TerminalVacuumJacobiGaugeSamples.denominator N (TerminalVacuumJacobiCoefficient.denominator s)) q') (rotation p' N i))
      (sampleBudget T d) (unit t) := by
  let U := unit t
  let S := R
  let P := (two*N)*(two*N)
  let A := numerator d r*S
  let D := denominator r*P
  let A' := numerator d s*S
  let D' := denominator s*P
  let O := phaseOrder N
  let v := remainder i O
  have hP := Common.one_le_mul two N Common.one_le_two hN
  have hR := Common.one_le_mul _ _ hP hP
  have hD' := Common.one_le_mul _ _ (coefficient_range d s hd).andE₁ hR
  have hO := order_positive N hN
  have hv : Γ ⊢[PRAAx] le v O := le_of_lt (remainder_range i O hO)
  have same := decay_snapshot q P S T d r s x t hR hd hT hr hs hq
  have refineClock := decay_later q q' t A' D' hq hq'
  have decay := distance_triangle_same (observation A D q) (observation A' D' q) (observation A' D' q') _ _ U
    (unit_positive t) same refineClock
  have phase := phase_later p p' O v t hO hv hp hp'
  have result := product_distance _ _ _ _ _ _ _ _ _ (unit_positive t) decay phase
    (root_sample_bounded p O v hO hv) (observation_bound q' A' D' hD')
  exact GaussianRationalDistanceOrder.distance_congr (.eqRefl _) (.eqRefl _)
    (by unfold sampleBudget; ipra_ring) (.eqRefl _) result

/-- Every literal damped sample agrees at independent phase, decay
and CM snapshot clocks. The cap can cover a whole fixed prefix. -/
theorem sample_close (p p' q q' N d r s H T x t : PTm n) (a b i : ZT n)
    (hN : Γ ⊢[PRAAx] le one N) (hd : Γ ⊢[PRAAx] le (num 5) d)
    (hT : Γ ⊢[PRAAx] le (radialSquare N H b i) T)
    (hr : Γ ⊢[PRAAx] le t r) (hs : Γ ⊢[PRAAx] le t s)
    (hq : Γ ⊢[PRAAx] le t q) (hq' : Γ ⊢[PRAAx] le t q')
    (hp : Γ ⊢[PRAAx] le (phasePrecisionFloor t) p) (hp' : Γ ⊢[PRAAx] le (phasePrecisionFloor t) p') :
    Γ ⊢[PRAAx] distanceBounded
      (holomorphicSample p q N (numerator d r) (denominator r) H a b i)
      (holomorphicSample p' q' N (numerator d s) (denominator s) H a b i)
      (sampleBudget T d) (unit t) :=
  rotated_close p p' q q' N d r s (radialSquare N H b i) T x t (holomorphicIndex N a b i)
    hN hd hT hr hs hq hq' hp hp'

/-- The literal damping and rotation gauge converges at independent
phase, Gaussian and CM coefficient clocks. -/
theorem gauge_close (p p' q q' N d r s H x t : PTm n) (a b : ZT n)
    (hN : Γ ⊢[PRAAx] le one N) (hd : Γ ⊢[PRAAx] le (num 5) d)
    (hr : Γ ⊢[PRAAx] le t r) (hs : Γ ⊢[PRAAx] le t s)
    (hq : Γ ⊢[PRAAx] le t q) (hq' : Γ ⊢[PRAAx] le t q')
    (hp : Γ ⊢[PRAAx] le (phasePrecisionFloor t) p) (hp' : Γ ⊢[PRAAx] le (phasePrecisionFloor t) p') :
    Γ ⊢[PRAAx] distanceBounded
      (gauge p q N (numerator d r) (denominator r) H a b)
      (gauge p' q' N (numerator d s) (denominator s) H a b)
      (sampleBudget (num 4*(H*H)) d) (unit t) := by
  have radius : Γ ⊢[PRAAx] le (radialCorrection H b) (num 4*(H*H)) :=
    mul_le_mul_left (num 4) (Common.monus_le_self _ _)
  exact rotated_close p p' q q' N d r s (radialCorrection H b) (num 4*(H*H)) x t (-phaseCorrection a b)
    hN hd radius hr hs hq hq' hp hp'

/-- A literal damped sample is bounded at any phase and Gaussian clock. -/
theorem sample_bound (p q N c e H : PTm n) (a b i : ZT n)
    (hN : Γ ⊢[PRAAx] le one N) (he : Γ ⊢[PRAAx] le one e) :
    Γ ⊢[PRAAx] bounded (holomorphicSample p q N c e H a b i) (two*C) one := by
  let O := phaseOrder N
  let v := remainder (holomorphicIndex N a b i) O
  have hO := order_positive N hN
  exact bounded_product_one_right (le_refl one)
    (observation_bound q _ _ (denominator_positive N e hN he))
    (root_sample_bounded p O v hO (le_of_lt (remainder_range (holomorphicIndex N a b i) O hO)))

#print axioms decay_close
#print axioms sample_close
#print axioms gauge_close
#print axioms sample_bound

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalVacuumJacobiGaugeSnapshot
