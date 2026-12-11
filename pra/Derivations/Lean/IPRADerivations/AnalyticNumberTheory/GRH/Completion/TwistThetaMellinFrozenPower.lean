import IPRADerivations.Analysis.Euler.Integration.GaussianEulerIntegrandName
import IPRADerivations.Analysis.Exponential.Names.Evaluators.GaussianExponentialRadiusIndependence
import IPRADerivations.Analysis.RationalArithmetic.Powers.GaussianPowers.GaussianRationalRoundedPower
import IPRADerivations.Core.BinderTactics
import IPRADerivations.Core.OrderTactics

/-! Freeze the time logarithm before evaluating the rational Mellin polynomial. -/

set_option autoImplicit false

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TwistThetaMellinFrozenPower

open_ipra
open LeanProofs.IPRA.Analysis
open GaussianCoefficientNameBounds (unit unit_positive bounded_radius_mono_one)
open GaussianEulerIntegrandName (source coefficient powerF powerData powerExponentF powerExponentData
  powerRadius power_input power_exponent_regular power_exponent_at powerClock)
open GaussianExponentialRadiusIndependence (same_input_precision)
open GaussianNameBounds (U)
open GaussianPositiveRationalLogarithm (logF data sample name_regular)
open GaussianRadiusExponentialName (input bounded_samples_at inputPrecision precision_budget index)
open GaussianRationalDistanceOrder (distance_congr distance_radius_mono distance_radius_mono_den distance_triangle_same)
open GaussianRationalHorner (qmul)
open GaussianRationalMetric (bounded distanceBounded)
open GaussianRationalPolynomialExponential (scalarSum)
open GaussianRationalRadiusExponentialLipschitz (factor scalar_sum_lipschitz)
open GaussianRationalReciprocal (bound_congr bounded_product)
open GaussianRationalRoundedPower (distance_mul_left_one)
open GaussianRootSchedule (binaryLength binary_length_correct)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def precision (M p : PTm n) : PTm n := p+binaryLength M
def cutoff (M L p : PTm n) : PTm n := index (M*L) (precision M p)
def logClock (M L p : PTm n) : PTm n := inputPrecision (M*L) (precision M p)
def logSample (M L p a b : PTm n) : PTm n := sample (logClock M L p) a b

ipra_subst precision
ipra_subst cutoff
ipra_subst logClock
ipra_subst logSample

private theorem logarithm_bound (a b L p : PTm n)
    (hs : Γ ⊢[PRAAx] GaussianPositiveRationalLogarithm.source a b)
    (hL : Γ ⊢[PRAAx] le (U logF (data a b)) L) :
    Γ ⊢[PRAAx] bounded (sample p a b) L one :=
  bounded_radius_mono_one hL (GaussianNameBounds.sample_bound logF (data a b) p (name_regular a b hs))

private theorem power_input_on_disk (z B a b M L : PTm n) (hs : Γ ⊢[PRAAx] source z B a b)
    (hM : Γ ⊢[PRAAx] bounded (coefficient z B) M one) (hL : Γ ⊢[PRAAx] le (U logF (data a b)) L) :
    Γ ⊢[PRAAx] input powerExponentF (M*L) (powerExponentData z B a b) := by
  refine .andI (power_exponent_regular z B a b hs) ?_
  ipra_enter with [hs, hM, hL] using [Syn.shift]
  let sh (t : PTm n) := Syn.shift t
  let t := powerClock (var 0) (sh z) (sh B) (sh a) (sh b)
  have bound := logarithm_bound (sh a) (sh b) (sh L) t hs.andE₂ hL
  have prod := bounded_product (coefficient (sh z) (sh B)) (sample t (sh a) (sh b))
    (sh M) one (sh L) one (le_refl one) (le_refl one) hM bound
  exact bound_congr (power_exponent_at (var 0) (sh z) (sh B) (sh a) (sh b)).eqSymm
    (.eqRefl _) (one_mul one) prod

/-- The genuine named Mellin power agrees with one finite Taylor series on
any supplied uniform disk. The log sample and cutoff depend on the disk
and time only, so the polynomial does not change with the query point. -/
theorem original_power_distance (z B a b M L p : PTm n) (hs : Γ ⊢[PRAAx] source z B a b)
    (hM : Γ ⊢[PRAAx] bounded (coefficient z B) M one)
    (hL : Γ ⊢[PRAAx] le (U logF (data a b)) L) :
    Γ ⊢[PRAAx] distanceBounded (ap2 powerF (precision M p) (powerData z B a b))
      (scalarSum (qmul (coefficient z B) (logSample M L p a b)) (cutoff M L p)) (num 3) (unit p) := by
  let R := M*L
  let P := precision M p
  let t := logClock M L p
  let K := cutoff M L p
  let f := powerExponentF
  let x := powerExponentData z B a b
  let c := coefficient z B
  let u := ap2 f t x
  let v := qmul c (sample t a b)
  let s := powerClock t z B a b
  have hT := unit_positive (Γ := Γ) t
  have hP := unit_positive (Γ := Γ) p
  have common := power_input_on_disk z B a b M L hs hM hL
  have qp := GaussianRadiusExponentialName.sample_at (Γ := Γ) f R P x
  have rebase := same_input_precision f (powerRadius z B a b) R x P (power_input z B a b hs) common
  have late : Γ ⊢[PRAAx] le p P := le_add_right _ _
  have path := distance_radius_mono_den hP (pw_le_pw_exp Common.one_le_two late)
    (distance_congr (.eqRefl _) qp (.eqRefl _) (.eqRefl _) rebase)
  have hts : Γ ⊢[PRAAx] le t s := le_add_right _ _
  have logs := GaussianNameEquivalence.point_at_later logF (data a b) t s (name_regular a b hs.andE₂) hts
  have exponentNear : Γ ⊢[PRAAx] distanceBounded u v (M*two) (unit t) :=
    distance_congr (power_exponent_at t z B a b).eqSymm (.eqRefl _) (.eqRefl _) (.eqRefl _)
      (distance_mul_left_one hT hM logs)
  have vu : Γ ⊢[PRAAx] bounded v R one := bound_congr (.eqRefl _) (.eqRefl _) (one_mul one)
    (bounded_product c (sample t a b) M one L one (le_refl one) (le_refl one) hM (logarithm_bound a b L t hs.andE₂ hL))
  have tail := scalar_sum_lipschitz u v R (M*two) (unit t) K hT (bounded_samples_at f R x t common.andE₂) vu exponentNear
  have size : Γ ⊢[PRAAx] le (M*unit p) (unit P) :=
    le_congr (mul_comm _ _) (pw_add two p (binaryLength M)).eqSymm
      (mul_le_mul_left (unit p) (binary_length_correct M).andE₁)
  have budget : Γ ⊢[PRAAx] le ((factor R K*(M*two))*unit p) (one*unit t) := by
    have q := precision_budget (Γ := Γ) R P
    have bound : Γ ⊢[PRAAx] le (num 4*factor R K*unit P) (unit t) := q
    ipra_le! with [size, bound]
  have near := distance_radius_mono _ _ _ _ _ _ hT hP budget tail
  exact distance_congr (.eqRefl _) (.eqRefl _) (by ipra_ring) (.eqRefl _)
    (distance_triangle_same _ _ _ _ _ _ hP path near)

#print axioms original_power_distance

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TwistThetaMellinFrozenPower
