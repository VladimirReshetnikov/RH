import IPRADerivations.Analysis.Barnes.FunctionalEquations.Duplication.GaussianBarnesCanonicalDuplicationNormalizerCoefficients
import IPRADerivations.Analysis.Barnes.FunctionalEquations.Hyperfactorial.Recurrence.GaussianBarnesCanonicalHyperfactorialRecurrence
import IPRADerivations.Analysis.Names.Arithmetic.NameTactics

/-!
# The actual Barnes duplication normalizer absorbs the Gauss factor

The two exponential names in the normalizer use the original positive
rational logarithm of one half and the original real logarithm of Gamma
at one half. At a half step the normalizer absorbs the actual scale
factor from the original Gamma duplication theorem.
-/

set_option autoImplicit false

namespace LeanProofs.IPRA.Analysis.GaussianBarnesCanonicalDuplicationNormalizer

open_ipra
open GaussianBarnesCanonicalDuplicationNormalizerCoefficients
  (quadraticWeight linearWeight quadratic_weight_step linear_weight_step)
open GaussianEuclideanDistanceName (pointCN)
open GaussianGammaCanonicalExponent (constantF constant_regular)
open GaussianGammaFiniteApproximantName (exponentialInputData exponential_input)
open GaussianGaussMultiplicationHalfPower (ratioPowerF ratioPowerData ratio_power_regular ratio_power_sum coefficient_congr)
open GaussianGaussMultiplicationPowerPerturbation (limitData)
open GaussianGaussMultiplicationPowerRate (powerF multiplier)
open GaussianNameArithmetic (addF addData multiplyF multiplyData multiply_fast)
open GaussianNameEquivalence (crossEquivalent cross_symm cross_trans)
open GaussianNamedGammaHalfShift (constant_sum)
open GaussianRationalHorner (positive_product)
open GaussianRationalSyntheticDivision (qone)
open GaussianStirlingGammaLogarithm (source arg gammaData gamma_regular native_disk)
open GaussianStirlingNames (logGammaF logGammaData log_gamma_regular)

variable {n : ℕ} {Γ : List (Fm PTm n)}

local notation "G" => GaussianGammaReciprocalInverse.gammaF
local notation "E" => GaussianRadiusExponentialName.nameF
local notation "Ed" => exponentialInputData
local notation "C" => constantF
local notation "M" => multiplyF
local notation "Md" => multiplyData
local notation "L" => logGammaF

abbrev quadraticF : PR 2 := ratioPowerF
def quadraticData (A B : PTm n) : PTm n := ratioPowerData (quadraticWeight A B) two
abbrev linearExponentF : PR 2 := M C L
def logHalfData : PTm n := logGammaData one two
def linearExponentData (w : PTm n) : PTm n := Md C L w logHalfData
abbrev linearF : PR 2 := E linearExponentF
def linearData (A B : PTm n) : PTm n := Ed linearExponentF (linearExponentData (linearWeight A B))
abbrev nameF : PR 2 := M quadraticF linearF
def data (A B : PTm n) : PTm n := Md quadraticF linearF (quadraticData A B) (linearData A B)

abbrev factorF : PR 2 := M powerF G
def factorData (A B : PTm n) : PTm n :=
  Md powerF G (limitData (arg A) A (two*B) two) (gammaData one two)

private theorem half_source : Γ ⊢[PRAAx] source (one : PTm n) two :=
  .andI (le_refl one) (le_succ_self one)

private theorem log_half_regular : Γ ⊢[PRAAx] pointCN L (logHalfData : PTm n) :=
  log_gamma_regular one two half_source

theorem regular (A B : PTm n) : Γ ⊢[PRAAx] pointCN nameF (data A B) :=
  multiply_fast _ _ _ _
    (ratio_power_regular (quadraticWeight A B) two (le_succ_self one))
    (GaussianStirlingLogDuplication.exponential_regular linearExponentF _
      (multiply_fast C L _ _ (constant_regular _) log_half_regular))

theorem linear_step (A B : PTm n) (hB : Γ ⊢[PRAAx] le one B) :
    Γ ⊢[PRAAx] crossEquivalent (M G linearF) linearF
      (Md G linearF (gammaData one two) (linearData (A+B) B)) (linearData A B) := by
  let x : PTm n := logHalfData
  let a := linearWeight (A+B) B
  let b := linearWeight A B
  let u := linearExponentData a
  let v := linearExponentData b
  have hx : Γ ⊢[PRAAx] pointCN L x := log_half_regular
  have hu : Γ ⊢[PRAAx] pointCN linearExponentF u := multiply_fast C L a x (constant_regular _) hx
  have hv : Γ ⊢[PRAAx] pointCN linearExponentF v := multiply_fast C L b x (constant_regular _) hx
  have sum : Γ ⊢[PRAAx] crossEquivalent (addF linearExponentF L) linearExponentF (addData u x) v := by
    dsimp only [u, v, linearExponentData]
    ipra_name_ring with [hx, constant_sum a qone b (linear_weight_step A B hB)]
  have last := GaussianGammaFoldedApproximantBalance.exponential_product_equivalent linearExponentF L linearExponentF
    _ _ _ u x v (exponential_input _ _ hu) (exponential_input _ _ hx) (exponential_input _ _ hv) sum
  have hγ := GaussianStirlingLogDuplication.exponential_gamma (Γ := Γ) (one : PTm n) two half_source
  have hlinA := GaussianStirlingLogDuplication.exponential_regular linearExponentF u hu
  have hlinB := GaussianStirlingLogDuplication.exponential_regular linearExponentF v hv
  have hexpL := GaussianStirlingLogDuplication.exponential_regular L x hx
  dsimp only [u, v, x, linearData, exponentialInputData, logHalfData] at last hγ hlinA hlinB hexpL ⊢
  ipra_name_ring with [last, hγ, gamma_regular one two half_source, hlinA, hlinB, hexpL]

theorem factor_regular (A B : PTm n) (h : Γ ⊢[PRAAx] source A B) :
    Γ ⊢[PRAAx] pointCN factorF (factorData A B) := by
  have hd := positive_product two B (le_succ_self one) h.andE₂
  have hs : Γ ⊢[PRAAx] source A (two*B) := .andI h.andE₁ hd
  have hp := GaussianGaussMultiplicationHalfPower.original_limit_power (arg A) A (two*B) two
    (le_succ_self one) hd (native_disk A (two*B) hs)
  have reg := cross_trans _ _ _ _ _ _ hp (cross_symm _ _ _ _ hp)
  exact multiply_fast _ _ _ _ reg (gamma_regular one two half_source)

theorem correction_step (A B : PTm n) (h : Γ ⊢[PRAAx] source A B) :
    Γ ⊢[PRAAx] crossEquivalent (M nameF factorF) nameF
      (Md nameF factorF (data (A+B) B) (factorData A B)) (data A B) := by
  let D := two*B
  let c := multiplier (arg A) D two
  have hTwo := le_succ_self (Γ := Γ) (one : PTm n)
  have hd : Γ ⊢[PRAAx] le one D := positive_product two B hTwo h.andE₂
  have hs : Γ ⊢[PRAAx] source A D := .andI h.andE₁ hd
  have bind := GaussianGaussMultiplicationHalfPower.original_limit_power (arg A) A D two hTwo hd (native_disk A D hs)
  have merged := ratio_power_sum (quadraticWeight (A+B) B) c two hTwo
  have target := coefficient_congr _ _ two hTwo (quadratic_weight_step A B h.andE₂)
  have hqa := ratio_power_regular (Γ := Γ) (quadraticWeight (A+B) B) two hTwo
  have hla : Γ ⊢[PRAAx] pointCN linearF (linearData (A+B) B) :=
    GaussianStirlingLogDuplication.exponential_regular (Γ := Γ) linearExponentF
      (linearExponentData (linearWeight (A+B) B)) (multiply_fast C L _ _ (constant_regular _) log_half_regular)
  have hga := gamma_regular (Γ := Γ) one two half_source
  dsimp only [data, factorData, quadraticData]
  ipra_name_ring with [bind, merged, target, linear_step A B h.andE₂, hqa, hla, hga]

theorem actual_Barnes_duplication_normalizer_half_step_closed :
    ([] : List (Fm PTm 0)) ⊢[PRAAx] univ 2
      (let A := var 0; let B := var 1
       source A B ⟶ crossEquivalent (M nameF factorF) nameF
         (Md nameF factorF (data (A+B) B) (factorData A B)) (data A B)) :=
  closeUniv 2 (.impI (correction_step _ _ Prf.hyp0))

end LeanProofs.IPRA.Analysis.GaussianBarnesCanonicalDuplicationNormalizer
