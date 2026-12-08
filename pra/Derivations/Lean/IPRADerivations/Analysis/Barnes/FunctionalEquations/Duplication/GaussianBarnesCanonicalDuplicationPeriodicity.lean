import IPRADerivations.Analysis.Barnes.FunctionalEquations.Duplication.GaussianBarnesCanonicalDuplicationGamma
import IPRADerivations.Analysis.Barnes.FunctionalEquations.Duplication.GaussianBarnesCanonicalDuplicationNormalizer
import IPRADerivations.Analysis.Names.Arithmetic.NameTactics

/-!
# The cleared half-period of the original Barnes duplication quotient

With `z=A/(2B)`, the original normalized four-factor product and
`G(2z)` advance by the same original Gamma sampler. The resulting
cross-product identity is the periodicity part of duplication.
-/

set_option autoImplicit false

namespace LeanProofs.IPRA.Analysis.GaussianBarnesCanonicalDuplicationPeriodicity

open_ipra
open GaussianBarnesCanonicalHyperfactorial (barnesData barnes_regular)
open GaussianBarnesCanonicalHyperfactorialBarnesStep (denominator_step)
open GaussianBarnesCanonicalHyperfactorialPowerStep (gamma_power_regular)
open GaussianBarnesCanonicalDuplicationShift (half_step gammaPairF gammaPairData)
open GaussianBarnesCanonicalDuplicationGamma (duplication_multiplier canonical_gamma)
open GaussianBarnesCanonicalDuplicationNormalizer (factorF factorData factor_regular correction_step)
open GaussianEuclideanDistanceName (pointCN)
open GaussianNameArithmetic (multiplyF multiplyData multiply_fast)
open GaussianNameEquivalence (crossEquivalent)
open GaussianRationalHorner (positive_product)
open GaussianStirlingGammaLogarithm (source gammaData gamma_regular)

variable {n : ℕ} {Γ : List (Fm PTm n)}

local notation "G" => GaussianBarnesCanonicalValue.nameF
local notation "T" => GaussianGammaReciprocalInverse.gammaF
local notation "N" => GaussianBarnesCanonicalDuplicationNormalizer.nameF
local notation "Nd" => GaussianBarnesCanonicalDuplicationNormalizer.data
local notation "P" => GaussianBarnesCanonicalDuplicationShift.nameF
local notation "Pd" => GaussianBarnesCanonicalDuplicationShift.data
local notation "M" => multiplyF
local notation "Md" => multiplyData

abbrev nameF : PR 2 := M N P
def data (A B : PTm n) : PTm n := Md N P (Nd A B) (Pd A B)
def gammaFactorData (A B : PTm n) : PTm n := gammaData (two*A) (two*B)
abbrev stepF : PR 2 := M nameF T
def stepData (A B : PTm n) : PTm n := Md nameF T (data A B) (gammaFactorData A B)

private theorem gamma_factor_regular (A B : PTm n) (h : Γ ⊢[PRAAx] source A B) :
    Γ ⊢[PRAAx] pointCN T (gammaFactorData A B) :=
  gamma_regular _ _ (GaussianStirlingNativeDuplication.double_source A (two*B)
    (.andI h.andE₁ (positive_product two B (le_succ_self one) h.andE₂)))

theorem regular (A B : PTm n) (hB : Γ ⊢[PRAAx] le one B) :
    Γ ⊢[PRAAx] pointCN nameF (data A B) :=
  multiply_fast _ _ _ _ (GaussianBarnesCanonicalDuplicationNormalizer.regular A B)
    (GaussianBarnesCanonicalDuplicationShift.regular A B hB)

theorem normalized_half_step (A B : PTm n) (h : Γ ⊢[PRAAx] source A B) :
    Γ ⊢[PRAAx] crossEquivalent nameF stepF (data (A+B) B) (stepData A B) := by
  have _ha := GaussianBarnesCanonicalDuplicationNormalizer.regular (Γ := Γ) (A+B) B
  have _hb := GaussianBarnesCanonicalDuplicationShift.regular A B h.andE₂
  have _hc := factor_regular A B h
  have _hd := gamma_factor_regular A B h
  have _hStep : Γ ⊢[PRAAx] crossEquivalent P (M P gammaPairF) (Pd (A+B) B)
      (Md P gammaPairF (Pd A B) (gammaPairData A B)) := half_step A B h.andE₁ h.andE₂
  have _hMult : Γ ⊢[PRAAx] crossEquivalent gammaPairF (M factorF T) (gammaPairData A B)
      (Md factorF T (factorData A B) (gammaFactorData A B)) := duplication_multiplier A B h
  have _hCorr := correction_step A B h
  ipra_name_ring using [data, stepData]

private theorem numerator_half_step (A B : PTm n) (h : Γ ⊢[PRAAx] source A B) :
    Γ ⊢[PRAAx] crossEquivalent G (M G T) (barnesData (A+B) B)
      (Md G T (barnesData A B) (gammaFactorData A B)) := by
  have _hG := barnes_regular A B h.andE₂
  have _hY := gamma_power_regular A B h.andE₁ h.andE₂
  have _h1 := canonical_gamma A B h
  have _h2 := GaussianStirlingNativeDuplication.gamma_rescale A B two h (le_succ_self one)
  have _h3 := denominator_step A B h.andE₁ h.andE₂
  ipra_name_ring using [gammaFactorData, GaussianBarnesCanonicalHyperfactorialBarnesStep.denominatorData]

theorem periodicity_cleared (A B : PTm n) (h : Γ ⊢[PRAAx] source A B) :
    Γ ⊢[PRAAx] crossEquivalent (M G nameF) (M G nameF)
      (Md G nameF (barnesData (A+B) B) (data A B))
      (Md G nameF (barnesData A B) (data (A+B) B)) := by
  have _ha := barnes_regular A B h.andE₂
  have _hb := regular A B h.andE₂
  have _ht := gamma_factor_regular A B h
  have _hNum := numerator_half_step A B h
  have _hNorm := normalized_half_step A B h
  ipra_name_ring using [stepData]

theorem actual_Barnes_duplication_half_period_cleared_closed :
    ([] : List (Fm PTm 0)) ⊢[PRAAx] univ 2
      (let A := var 0; let B := var 1
       source A B ⟶ crossEquivalent (M G nameF) (M G nameF)
         (Md G nameF (barnesData (A+B) B) (data A B))
         (Md G nameF (barnesData A B) (data (A+B) B))) :=
  closeUniv 2 (.impI (periodicity_cleared _ _ Prf.hyp0))

end LeanProofs.IPRA.Analysis.GaussianBarnesCanonicalDuplicationPeriodicity
