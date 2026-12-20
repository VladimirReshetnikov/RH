import IPRADerivations.Analysis.Barnes.Growth.GaussianBarnesCanonicalDiskBound
import IPRADerivations.Analysis.Barnes.CanonicalProducts.Values.GaussianBarnesCanonicalSingleExponential
import IPRADerivations.Analysis.Barnes.Taylor.CenteredCharts.GaussianBarnesCanonicalCenteredExponentialShift
import IPRADerivations.Analysis.FiniteOperations.FiniteSums.GaussianUniformFiniteSumBound
import IPRADerivations.Analysis.Names.FiniteOperations.Sums.Observations.GaussianNamedBoundedSumObservation
import IPRADerivations.Analysis.Names.Approximation.GaussianSampleRadius
import IPRADerivations.Analysis.Exponential.Estimates.Magnitude.GaussianExponentialSampleBounds

/-!
# Disk-uniform bounds for the original Barnes central exponential

The retained correction is an actual finite sum with an explicit uniform
row bound. Add its bound to the original prefactor exponent bound, then
add the original logarithmic tail bound for the cofinal central scalar.
All resulting sample caps depend only on the disk radius.
-/

set_option autoImplicit false

namespace LeanProofs.IPRA.Analysis.GaussianBarnesCanonicalCentralUniformBound

open_ipra
open GaussianBarnesCanonicalCorrectionShift (total body parameters body_at subst_parameters)
open GaussianBarnesCanonicalDiskBound (prefactorRadius radius_le)
open GaussianBarnesCanonicalFactor (exponentRadius correction_bound)
open GaussianBarnesCanonicalLogCofinal (source)
open GaussianBarnesCanonicalLogSchedule (initial)
open GaussianBarnesCanonicalSingleExponential (prefactorExponentData prefixF prefixData exponentF exponentData)
open GaussianCoefficientNameBounds (bounded_radius_mono_one)
open GaussianGammaCanonicalExponent (constantF constant_at constant_regular)
open GaussianGammaFiniteApproximantName (exponentialInputData exponential_input)
open GaussianNameBounds (U)
open GaussianNamedMultiplyRate (sampleBound sample_bound_at)
open GaussianRadiusExponentialLipschitzRate (factor)
open GaussianRationalMetric (bounded)
open GaussianRationalReciprocal (bound_congr)

variable {n : ℕ} {Γ : List (Fm PTm n)}

local notation "E" => GaussianRadiusExponentialName.nameF
local notation "P" => GaussianBarnesCanonicalPrefactorInverse.exponentF
local notation "L" => GaussianBarnesCanonicalLogCofinal.nameF
local notation "ld" => GaussianBarnesCanonicalLogCofinal.data

def correctionCap (R N : PTm n) : PTm n := N*exponentRadius R
def prefixArgumentCap (R : PTm n) : PTm n := (prefactorRadius R+prefactorRadius R)+correctionCap R (initial R)
def centralArgumentCap (R : PTm n) : PTm n := prefixArgumentCap R+GaussianBarnesCanonicalFiniteLog.radius R
def prefixCap (R : PTm n) : PTm n := factor (two*prefixArgumentCap R+two)
def centralCap (R : PTm n) : PTm n := factor (two*centralArgumentCap R+two)
def prefixUGain (R : PTm n) : PTm n := two*prefixCap R+two
def centralUGain (R : PTm n) : PTm n := two*centralCap R+two

theorem correction_total_bound (z R B N : PTm n) (hz : Γ ⊢[PRAAx] source z R B) : Γ ⊢[PRAAx]
    bounded (total z B N) (correctionCap R N) one := by
  refine GaussianUniformFiniteSumBound.uniform_sum_bound body N (parameters z B) (exponentRadius R) one
    (le_refl one) (.allI (.impI ?_))
  let a (x : PTm n) := Syn.shift x
  let Δ := lt (var 0) (a N) :: Γ.map Fm.shift
  have hs : Δ ⊢[PRAAx] source (a z) (a R) (a B) := by simpa [Δ,a,Fm.shift,Syn.shift] using hz.shift.wk
  have row := correction_bound (a z) (a R) (a B) (ConciseIPRA.PTm.succ (var 0))
    (.andI hs.andE₁ (.andI (zero_lt_succ _) hs.andE₂))
  simpa only [Δ,a,Syn.shift,subst_parameters,exponentRadius,LeanProofs.IPRA.PTm.subst_add,LeanProofs.IPRA.PTm.subst_mul,
    one,ConciseIPRA.PTm.subst_succ,ConciseIPRA.PTm.subst_zero] using
    bound_congr (body_at (var 0) (a z) (a B)).eqSymm (.eqRefl _) (.eqRefl _) row

private theorem constant_samples (x A : PTm n) (h : Γ ⊢[PRAAx] bounded x A one) :
    Γ ⊢[PRAAx] sampleBound constantF x A := by
  ipra_enter with [hs := h] using [one]
  simpa only [sampleBound,Syn.shift] using bound_congr (constant_at (var 0) (Syn.shift x)).eqSymm
    (.eqRefl _) (.eqRefl _) hs

private theorem widen_samples (f : PR 2) (x A C : PTm n) (hA : Γ ⊢[PRAAx] le A C)
    (h : Γ ⊢[PRAAx] sampleBound f x A) : Γ ⊢[PRAAx] sampleBound f x C := by
  ipra_enter with [hs := h, hAs := hA]
  let a (v : PTm n) := Syn.shift v
  simpa only [sampleBound,a,Syn.shift] using
    bounded_radius_mono_one hAs (sample_bound_at f (a x) (a A) (var 0) hs)

theorem prefix_argument_samples (z R B : PTm n) (hz : Γ ⊢[PRAAx] source z R B) : Γ ⊢[PRAAx]
    sampleBound prefixF (prefixData z R B) (prefixArgumentCap R) := by
  have pref := GaussianBarnesCanonicalPrefactorInverse.exponent_input (Γ := Γ) z B
  have size := radius_le z R B hz
  have pre := widen_samples P (prefactorExponentData z B) (GaussianBarnesCanonicalPrefactorInverse.exponentRadius z B)
    (prefactorRadius R+prefactorRadius R) (add_le_add₂ size size) pref.andE₂
  have correction := constant_samples (total z B (initial R)) (correctionCap R (initial R))
    (correction_total_bound z R B (initial R) hz)
  exact GaussianNamedBoundedSumObservation.sample_bounds P constantF (prefactorExponentData z B) (total z B (initial R))
    _ _ pre correction

theorem central_argument_samples (z R B : PTm n) (hz : Γ ⊢[PRAAx] source z R B) : Γ ⊢[PRAAx]
    sampleBound exponentF (exponentData z R B) (centralArgumentCap R) :=
  GaussianNamedBoundedSumObservation.sample_bounds prefixF L (prefixData z R B) (ld z R B) _ _
    (prefix_argument_samples z R B hz) (GaussianBarnesCanonicalTailExponential.log_input z R B hz).andE₂

private theorem exponential_samples (f : PR 2) (x C : PTm n)
    (h : Γ ⊢[PRAAx] GaussianEuclideanDistanceName.pointCN f x) (hC : Γ ⊢[PRAAx] sampleBound f x C) :
    Γ ⊢[PRAAx] sampleBound (E f) (exponentialInputData f x) (factor (two*C+two)) :=
  GaussianCyclicExponentialSamples.exponential_samples_of_le f (U f x) (two*C+two) x
    (exponential_input f x h) (GaussianSampleRadius.radius_le f x C (sample_bound_at f x C zero hC))

theorem prefix_samples (z R B : PTm n) (hz : Γ ⊢[PRAAx] source z R B) : Γ ⊢[PRAAx]
    sampleBound (E prefixF) (exponentialInputData prefixF (prefixData z R B)) (prefixCap R) :=
  exponential_samples prefixF (prefixData z R B) (prefixArgumentCap R)
    (GaussianNameArithmetic.add_fast P constantF _ _
      (GaussianBarnesCanonicalPrefactorInverse.exponent_input z B).andE₁ (constant_regular _))
    (prefix_argument_samples z R B hz)

theorem central_samples (z R B : PTm n) (hz : Γ ⊢[PRAAx] source z R B) : Γ ⊢[PRAAx]
    sampleBound (E exponentF) (GaussianBarnesCanonicalCenteredExponentialShift.baseData z R B) (centralCap R) :=
  exponential_samples exponentF (exponentData z R B) (centralArgumentCap R)
    (GaussianBarnesCanonicalSingleExponential.exponent_regular z R B hz) (central_argument_samples z R B hz)

theorem prefix_U_le (z R B : PTm n) (hz : Γ ⊢[PRAAx] source z R B) : Γ ⊢[PRAAx]
    le (U (E prefixF) (exponentialInputData prefixF (prefixData z R B))) (prefixUGain R) :=
  GaussianSampleRadius.radius_le _ _ _ (sample_bound_at _ _ _ zero (prefix_samples z R B hz))

theorem central_U_le (z R B : PTm n) (hz : Γ ⊢[PRAAx] source z R B) : Γ ⊢[PRAAx]
    le (U (E exponentF) (GaussianBarnesCanonicalCenteredExponentialShift.baseData z R B)) (centralUGain R) :=
  GaussianSampleRadius.radius_le _ _ _ (sample_bound_at _ _ _ zero (central_samples z R B hz))

theorem actual_Barnes_central_scalar_disk_bound_closed : ([] : List (Fm PTm 0)) ⊢[PRAAx] univ 3
    (source (var 0) (var 1) (var 2) ⟶
      sampleBound (E exponentF) (GaussianBarnesCanonicalCenteredExponentialShift.baseData (var 0) (var 1) (var 2))
        (centralCap (var 1))) :=
  closeUniv 3 (.impI (central_samples (var 0) (var 1) (var 2) Prf.hyp0))

end LeanProofs.IPRA.Analysis.GaussianBarnesCanonicalCentralUniformBound
