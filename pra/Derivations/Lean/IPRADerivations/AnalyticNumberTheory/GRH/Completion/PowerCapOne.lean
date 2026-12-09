import IPRADerivations.AnalyticNumberTheory.GRH.Completion.PowerCapMellin
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.KernelShiftCentre
import IPRADerivations.Analysis.Euler.HarmonicLogarithms.Algebra.GaussianHarmonicIntervalPower

/-!
# The sampled Mellin power at `y = 1`

Notation of `GaussianEulerIntegrandName`: `point(p, Z, B, a, b)` is the sample at the clock `p` of
the named power `(a/b)^c = exp(c · L(a/b))`, `c = Z/B − 1`, with the positive rational logarithm
name `L`. At the time `y = b/b = 1` the logarithm name is equivalent to the constant `0` (its
harmonic representative has the samples `embed(interval(b, b, Q)) = 0` exactly), so the power
name is equivalent to the constant `1` whatever the exponent `c` is.

Proved here, as object derivations for free terms (`1 ≤ B`, `1 ≤ b`):

* `harmonic_zero`, `log_zero`: `L_h(b/b) ≡ 0` and `L(b/b) ≡ 0` as names;
* `exponent_zero`: `c · L(b/b) ≡ 0`;
* `power_name_one`: the power name `(b/b)^c` is `≡` the constant `1`
  (through `exp(c·L) ≡ exp(L) ≡ b/b = 1`, `GaussianPositiveRationalLogarithm.exponential_fraction`);
* `mellin_power_one`: **`|point(p, Z, B, b, b) − 1| ≤ 2/2^m`** for every `m ≤ p`;
* `centre_head_one`: the head sample of `KernelShiftCentre.centre_closed_form_split` at the lower
  node `lo = a₀/b`, `a₀ = b + o`, is within `2/2^m` of `1` when the offset is `o = 0`
  (`m ≤ p(x)`, `1 ≤ B(x)`).

Not proved here: nothing beyond the displayed hypotheses; the offset `o = 0` is an explicit
hypothesis of `centre_head_one`.
-/

set_option autoImplicit false
set_option maxHeartbeats 1600000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.PowerCapOne

open_ipra
open LeanProofs.IPRA.Analysis
open GaussianCoefficientNameBounds (unit unit_positive)
open GaussianEulerIntegrandName (coefficient powerF powerData powerExponentF powerExponentData powerRadius)
open GaussianEulerPowerIncrement (point)
open GaussianGammaCanonicalExponent (constantF constant_at constant_regular)
open GaussianGammaEulerHeadShift (shifted)
open GaussianGammaWeierstrassApproximant (constant_product_cross constant_data_cross)
open GaussianNameEquivalence (crossEquivalent cross_trans cross_symm cross_at cross_to_diagonal diagonal_refl)
open GaussianPositiveRationalLogarithm (logF)
open GaussianRationalHorner (qzero)
open GaussianRationalMetric (distanceBounded)
open GaussianRationalDistanceOrder (distance_congr distance_two_errors)
open GaussianRationalSyntheticDivision (qone)
open PrimeRemainderDyadicLaplaceQuadrature (Grid nodeDen)
open SignedGammaWindowSelection.Grid (scalarAt)
open KernelShiftCentre (lowNode)

variable {n : ℕ} {Γ : List (Fm PTm n)}

/-- The harmonic logarithm of `b/b` is the constant `0`: its samples are exactly `0`. -/
theorem harmonic_zero (b : PTm n) (hb : Γ ⊢[PRAAx] le one b) :
    Γ ⊢[PRAAx] crossEquivalent GaussianHarmonicLogarithmName.nameF constantF (GaussianHarmonicLogarithmName.data b b) qzero := by
  apply GaussianNameConjugation.equal_samples_cross _ _ _ _
    (GaussianHarmonicLogarithmName.name_regular b b (.andI hb hb)) (constant_regular _)
  refine .allI ?_
  have e := ((GaussianHarmonicLogarithmName.sample_at (Γ := Γ.map Fm.shift) (var 0) (Syn.shift b) (Syn.shift b)).eqTrans
    (GaussianHarmonicIntervalPower.interval_self_zero (Syn.shift b) _)).eqTrans (constant_at (var 0) qzero).eqSymm
  simpa only [Syn.shift, GaussianHarmonicLogarithmName.subst_data, GaussianRationalHorner.subst_qzero,
    GaussianHarmonicLogarithmName.sample] using e

/-- `L(b/b) ≡ 0`. -/
theorem log_zero (b : PTm n) (hb : Γ ⊢[PRAAx] le one b) :
    Γ ⊢[PRAAx] crossEquivalent logF constantF (GaussianPositiveRationalLogarithm.data b b) qzero :=
  cross_trans _ _ _ _ _ _ (GaussianHarmonicLogarithmName.cross_original b b (.andI hb hb)) (harmonic_zero b hb)

/-- `c · L(b/b) ≡ 0`. -/
theorem exponent_zero (Z B b : PTm n) (hb : Γ ⊢[PRAAx] le one b) :
    Γ ⊢[PRAAx] crossEquivalent powerExponentF constantF (powerExponentData Z B b b) qzero := by
  let c := coefficient Z B
  have m1 := GaussianNameArithmetic.multiply_equivalent constantF constantF logF constantF c c
    (GaussianPositiveRationalLogarithm.data b b) qzero (constant_regular c) (constant_regular c)
    (GaussianPositiveRationalLogarithm.name_regular b b (.andI hb hb)) (constant_regular qzero)
    (diagonal_refl _ c) (cross_to_diagonal _ _ _ _ (log_zero b hb))
  exact cross_trans _ _ _ _ _ _ m1 (cross_trans _ _ _ _ _ _ (constant_product_cross c qzero)
    (constant_data_cross _ _ (GaussianRationalSyntheticDivision.qmul_zero_right c)))

/-- `b/b = 1` as canonical Gaussian rationals. -/
theorem fraction_self (b : PTm n) (hb : Γ ⊢[PRAAx] le one b) :
    Γ ⊢[PRAAx] GaussianPositiveRationalLogarithm.fraction b b ≐ qone :=
  GaussianRationalHorner.canonical_unique _ _ _ b (GaussianRationalHorner.ofGaussian_canonical _ _ hb)
    GaussianRationalSyntheticDivision.qone_canonical hb (GaussianRationalHorner.ofGaussian_represents _ _ hb)
    (GaussianRationalReciprocal.qone_represents_scaled b)

/-- **The power name at `y = 1` is the constant `1`.** -/
theorem power_name_one (Z B b : PTm n) (hB : Γ ⊢[PRAAx] le one B) (hb : Γ ⊢[PRAAx] le one b) :
    Γ ⊢[PRAAx] crossEquivalent powerF constantF (powerData Z B b b) qone := by
  have hs : Γ ⊢[PRAAx] GaussianPositiveRationalLogarithm.source b b := .andI hb hb
  have toLog : Γ ⊢[PRAAx] crossEquivalent powerExponentF logF (powerExponentData Z B b b)
      (GaussianPositiveRationalLogarithm.data b b) :=
    cross_trans _ _ _ _ _ _ (exponent_zero Z B b hb) (cross_symm _ _ _ _ (log_zero b hb))
  have expCross := GaussianExponentialRadiusIndependence.independent_radii_proper powerExponentF logF
    (powerRadius Z B b b) (GaussianPositiveRationalLogarithm.radius b b) (powerExponentData Z B b b)
    (GaussianPositiveRationalLogarithm.data b b) (GaussianEulerIntegrandName.power_input Z B b b (.andI hB hs))
    (GaussianPositiveRationalLogarithm.exponential_input b b hs) toLog
  exact cross_trans _ _ _ _ _ _ expCross (cross_trans _ _ _ _ _ _
    (GaussianPositiveRationalLogarithm.exponential_fraction b b hs) (constant_data_cross _ _ (fraction_self b hb)))

/-- **The sampled power at `y = 1`**: `|point(p, Z, B, b, b) − 1| ≤ 2/2^m` for `m ≤ p`. -/
theorem mellin_power_one (p m Z B b : PTm n) (hB : Γ ⊢[PRAAx] le one B) (hb : Γ ⊢[PRAAx] le one b)
    (hm : Γ ⊢[PRAAx] le m p) :
    Γ ⊢[PRAAx] distanceBounded (point p Z B b b) qone two (unit m) :=
  distance_congr (.eqRefl _) (constant_at p qone) (.eqRefl _) (.eqRefl _)
    (distance_two_errors _ _ _ _ _ (unit_positive p) (unit_positive p) (unit_positive m)
      (GaussianExponentialReference.unit_monotone hm) (GaussianExponentialReference.unit_monotone hm)
      (cross_at _ _ _ _ p p (power_name_one Z B b hB hb)))

/-- **The head sample of the centre closed form at offset `0`** is within `2/2^m` of `1`. -/
theorem centre_head_one (g : Grid) (p z B : PTm 1) (x m : PTm n)
    (hB : Γ ⊢[PRAAx] le one (scalarAt B x)) (ho : Γ ⊢[PRAAx] scalarAt g.offset x ≐ zero)
    (hm : Γ ⊢[PRAAx] le m (scalarAt p x)) :
    let z' := shifted (scalarAt z x) (scalarAt B x)
    Γ ⊢[PRAAx] distanceBounded
      (point (scalarAt p x) (shifted z' (scalarAt B x)) (scalarAt B x) (lowNode g x) (nodeDen g x)) qone two (unit m) := by
  intro z'
  let px := scalarAt p x
  let Z := shifted z' (scalarAt B x)
  let Bx := scalarAt B x
  let b := nodeDen g x
  have time : Γ ⊢[PRAAx] lowNode g x ≐ b := (congrAdd (.eqRefl b) ho).eqTrans (add_zero b)
  have eP : Γ ⊢[PRAAx] point px Z Bx (lowNode g x) b ≐ point px Z Bx b b := by
    ipra_congr (point (var 0) (var 1) (var 2) (var 3) (var 4) : PTm 5) with
      [.eqRefl px, .eqRefl Z, .eqRefl Bx, time, .eqRefl b] using [point]
  exact distance_congr eP.eqSymm (.eqRefl _) (.eqRefl _) (.eqRefl _)
    (mellin_power_one px m Z Bx b hB (unit_positive _) hm)

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.PowerCapOne
