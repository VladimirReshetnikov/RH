import IPRADerivations.Core.BinderTactics
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TwistThetaGaussianSchedule
import IPRADerivations.Analysis.Names.FiniteOperations.Products.Bounds.GaussianBoundedConstantProductName
import IPRADerivations.Analysis.Exponential.Estimates.Lipschitz.GaussianRadiusExponentialLipschitzRate

/-! Freeze the named π factor at an independently chosen, common
precision. The modulus bound on the rational multiplier, rather than
its unreduced numerator or denominator, pays the argument error. -/

set_option autoImplicit false

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TwistThetaPiFrozenArgument

open_ipra
open LeanProofs.IPRA.Analysis
open GaussianBoundedConstantProductName (clock data input nameF sample_at ordinary_product_identity)
open GaussianCoefficientNameBounds (unit unit_positive)
open GaussianDominantPairAlgebra (radiusPoint)
open GaussianGammaCanonicalExponent (constantF constant_at)
open GaussianNameEquivalence (crossEquivalent cross_symm cross_trans point_at)
open GaussianNamedInverseRate (independentRate denominator_positive rateNumerator rateDenominator)
open GaussianRationalDistanceOrder (distance_congr distance_radius_mono)
open GaussianRationalHorner (positive_product qmul)
open GaussianRationalMetric (bounded distanceBounded)
open GaussianRationalReciprocal (bound_congr bounded_product_one)
open GaussianRationalRoundedPower (distance_mul_left_one)
open GaussianRationalSyntheticDivision (qmul_congr)
open TwistThetaGaussianSchedule (piNumerator piDenominator pi_sample_at)

variable {n : ℕ} {Γ : List (Fm PTm n)}
local notation "𝔞" t:max => Groth.ι (Q.mk _ t)

abbrev piF : PR 2 := GaussianGammaHalfPiName.nameF
abbrev scaleF : PR 2 := nameF piF
def scaledData (T z x : PTm n) : PTm n := data T z x
def frozen (h z : PTm n) : PTm n := qmul z (ap2 piF h zero)
def scaleRadius (T x : PTm n) : PTm n := T*GaussianNameBounds.U piF x

ipra_subst scaledData
ipra_subst frozen [subst_ap2, PTm.subst_zero]
ipra_subst scaleRadius

/-- The frozen value reads the original π observation as a rational fraction. -/
theorem frozen_readback (h z : PTm n) :
    Γ ⊢[PRAAx] frozen h z ≐ qmul z (radiusPoint (piNumerator h) (piDenominator h)) :=
  qmul_congr (.eqRefl z) (pi_sample_at h zero)

private theorem pi_input_independence (h x : PTm n) : Γ ⊢[PRAAx] ap2 piF h x ≐ ap2 piF h zero :=
  (GaussianGammaHalfPiName.sample_at h x).eqTrans (GaussianGammaHalfPiName.sample_at h zero).eqSymm

/-- An arbitrary rational multiplier of modulus at most `T` admits
replacement of the original π sample by the finite sample at `h`. -/
theorem frozen_argument_distance (T z x p h : PTm n) (hz : Γ ⊢[PRAAx] bounded z T one) :
    Γ ⊢[PRAAx] distanceBounded (ap2 scaleF p (scaledData T z x)) (frozen h z)
      (unit h+T*unit p) (unit h*unit p) := by
  let j := clock p T
  let H := unit h
  let P := unit p
  let J := unit j
  have hH := unit_positive (Γ := Γ) h
  have hP := unit_positive (Γ := Γ) p
  have hJ := unit_positive (Γ := Γ) j
  have regular := GaussianGammaHalfPiName.name_regular (Γ := Γ) x
  have raw := distance_mul_left_one (positive_product _ _ hJ hH) hz (point_at piF x j h regular)
  have aligned := distance_congr (sample_at piF p T z x).eqSymm
    (qmul_congr (.eqRefl z) (pi_input_independence h x)) (.eqRefl _) (.eqRefl _) raw
  have funding : Γ ⊢[PRAAx] le (T*P) J := GaussianFastValueCut.query_budget T p
  have pay : Γ ⊢[PRAAx] le ((T*(J+H))*(H*P)) ((H+T*P)*(J*H)) := by
    ipra_le (𝔞 H)^2*sl funding
  exact distance_radius_mono _ _ _ _ _ _ (positive_product _ _ hJ hH) (positive_product _ _ hH hP) pay aligned

/-- The two separately clocked products have the same name value. -/
theorem change_scale_clock (S T z x : PTm n)
    (hS : Γ ⊢[PRAAx] bounded z S one) (hT : Γ ⊢[PRAAx] bounded z T one) :
    Γ ⊢[PRAAx] crossEquivalent scaleF scaleF (scaledData S z x) (scaledData T z x) := by
  have pi := GaussianGammaHalfPiName.name_regular (Γ := Γ) x
  have left := ordinary_product_identity piF S z x (.andI pi hS)
  have right := ordinary_product_identity piF T z x (.andI pi hT)
  exact cross_trans _ _ _ _ _ _ left (cross_symm _ _ _ _ right)

private theorem frozen_rate (T z x h : PTm n) (hz : Γ ⊢[PRAAx] bounded z T one) :
    Γ ⊢[PRAAx] independentRate scaleF constantF (scaledData T z x) (frozen h z) T (unit h) := by
  ipra_enter with [hz] using [independentRate, subst_scaledData, subst_frozen, unit, pw, subst_ap2]
  let sh (u : PTm n) := Syn.shift (Syn.shift u)
  let p : PTm (n+2) := var 1
  let q : PTm (n+2) := var 0
  let H := unit (sh h)
  let P := unit p
  let Q := unit q
  let A := sh T
  let Δ := Γ.map (Fm.shift ∘ Fm.shift)
  have hH := unit_positive (Γ := Δ) (sh h)
  have raw := frozen_argument_distance A (sh z) (sh x) p (sh h) hz
  have pay : Δ ⊢[PRAAx] le ((H+A*P)*rateDenominator H p q) (rateNumerator A H p q*(H*P)) := by
    unfold rateNumerator rateDenominator
    ipra_le (𝔞 H)^2*(𝔞 P)^2
  exact distance_congr (.eqRefl _) (constant_at q (frozen (sh h) (sh z))).eqSymm (.eqRefl _) (.eqRefl _)
    (distance_radius_mono _ _ _ _ _ _ (positive_product _ _ hH (unit_positive p)) (denominator_positive H p q hH) pay raw)

theorem scaled_input (T z x : PTm n) (hz : Γ ⊢[PRAAx] bounded z T one) :
    Γ ⊢[PRAAx] GaussianRadiusExponentialName.input scaleF (scaleRadius T x) (scaledData T z x) := by
  have regular := GaussianGammaHalfPiName.name_regular (Γ := Γ) x
  refine .andI (GaussianBoundedConstantProductName.name_regular piF T z x (.andI regular hz)) ?_
  ipra_enter with [hz, regular] using [GaussianRadiusExponentialName.boundedSamples, subst_scaledData, subst_scaleRadius, one]
  let sh (u : PTm n) := Syn.shift u
  let p : PTm (n+1) := var 0
  have raw := bounded_product_one hz (GaussianNameBounds.sample_bound piF (sh x) (clock p (sh T)) regular)
  exact bound_congr (sample_at piF p (sh T) (sh z) (sh x)).eqSymm (.eqRefl _) (.eqRefl _) raw

private theorem frozen_input (T z x h : PTm n) (hz : Γ ⊢[PRAAx] bounded z T one) :
    Γ ⊢[PRAAx] GaussianRadiusExponentialName.input constantF (scaleRadius T x) (frozen h z) := by
  have original := GaussianNameBounds.sample_bound (Γ := Γ) piF x h (GaussianGammaHalfPiName.name_regular x)
  have fixed := bound_congr (pi_input_independence h x) (.eqRefl _) (.eqRefl _) original
  exact GaussianSignedNameExponentialOrder.constant_input (frozen h z) (scaleRadius T x) (bounded_product_one hz fixed)

/-- The actual nested exponential name can use the same frozen π
argument across all rows, with a Lipschitz factor uniform in the
representations of their rational multipliers. -/
theorem frozen_exponential_rate (T z x h : PTm n) (hz : Γ ⊢[PRAAx] bounded z T one) :
    let R := scaleRadius T x
    Γ ⊢[PRAAx] independentRate (GaussianRadiusExponentialName.nameF scaleF) (GaussianRadiusExponentialName.nameF constantF)
      (GaussianRadiusExponentialName.data R (scaledData T z x)) (GaussianRadiusExponentialName.data R (frozen h z))
      (GaussianRadiusExponentialLipschitzRate.factor R*T) (unit h) :=
  GaussianRadiusExponentialLipschitzRate.independent_rate scaleF constantF (scaleRadius T x) (scaledData T z x)
    (frozen h z) T (unit h) (.andI (unit_positive h) (.andI (scaled_input T z x hz)
      (.andI (frozen_input T z x h hz) (frozen_rate T z x h hz))))

#print axioms frozen_argument_distance
#print axioms change_scale_clock
#print axioms frozen_exponential_rate

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TwistThetaPiFrozenArgument
