import IPRADerivations.Algebra.DividedPowers.ProjectedLogRows
import IPRADerivations.Algebra.FiniteSeries.ParameterCorrection
import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.QuadraticPeriod
import IPRADerivations.AnalyticNumberTheory.ArithmeticFunctions.Factorization.PrimePowerConsecutive

/-! # An exact slope coefficient from the projected logarithm

Use zero through degree p. Above p, correct the logarithm by a
multiple of the complementary power of X. The consecutive-index
bound leaves enough precision for the residue of every coordinate. -/

set_option autoImplicit false
set_option maxHeartbeats 1950000
set_option maxRecDepth 7400

namespace LeanProofs.IPRA.Algebra.DividedPowers.Cleared

open_ipra
open LeanProofs.IPRA.Algebra.FiniteSeries
open LeanProofs.IPRA.AnalyticNumberTheory.Primes (prime)
open LeanProofs.IPRA.Foundations.MasterCertificate (entry sequence subst_sequence sequence_decode)
open Coefficients CoordinateCoefficients
open LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic (quadratic_period_gap)
open LeanProofs.IPRA.AnalyticNumberTheory.ExponentialScales (inertDegree inert_width subst_inertDegree)
open LeanProofs.IPRA.AnalyticNumberTheory.PrimePowerCancellation (consecutive_scaled_lt)
open LeanProofs.IPRA.Analysis.RationalArithmetic (select subst_select select_zero select_one)
open LeanProofs.IPRA.Algebra.FiniteAlgebra (project_zero)

variable [Coefficients] {n : ℕ} {Γ : List (Fm PTm n)}

def logCorrection (q p F R S X V y j A : PTm n) :=
  let B := translatedSlopeTarget q p F R S X (pred (pw p two)) y j
  select (eqb (monus j p) zero)
    (parameterCorrection q p F R S (inertDegree p) (p+one) X V (inst2 derivativeWeight j p) A B)
    (coeffZero q F)
omit [Coefficients] in
ipra_subst logCorrection [subst_translatedSlopeTarget,pw,subst_select,subst_eqb,
  subst_parameterCorrection,subst_inertDegree,subst_inst2,subst_coeffZero]

variable [ModularCoefficients]

theorem translated_slope_low (q p D R S X y j : PTm n)
    (hp : Γ ⊢[PRAAx] prime p) (hq : Γ ⊢[PRAAx] le one q)
    (hj : Γ ⊢[PRAAx] le one j) (hd : Γ ⊢[PRAAx] le j p) :
    Γ ⊢[PRAAx] translatedSlopeTarget q p D R S X (pred (pw p two)) y j ≐ coeffZero q D := by
  let m := pred (pw p two)
  have read : Γ ⊢[PRAAx] inst2 degreeClassWeight j (pairT m (succ p)) ≐
      select (eqb (rem j m) (rem (succ p) m)) zero one := by
    ipra_eval [degreeClassWeight,subst_select,subst_eqb,rem]
  have z := read.eqTrans (select_zero _ _ _ (eqb_of_ne (quadratic_period_gap p j hp.andE₁ hj hd)))
  unfold translatedSlopeTarget
  exact ModularCoefficients.coeff_scale_dvd _ _ _ _ hq ((congrAp2 remF z (.eqRefl q)).eqTrans (rem_zero q))

omit [ModularCoefficients] in
theorem log_correction_low (q p F R S X V y j A : PTm n)
    (hj : Γ ⊢[PRAAx] le j p) :
    Γ ⊢[PRAAx] logCorrection q p F R S X V y j A ≐ coeffZero q F :=
  select_one _ _ _ (eqb_of_eq hj)

variable [MonicCoefficients] [CoordinateCoefficients]

theorem log_correction_high (p d F R S X U V y j A : PTm n)
    (hp : Γ ⊢[PRAAx] prime p) (h₃ : Γ ⊢[PRAAx] le (succ two) p)
    (hq : Γ ⊢[PRAAx] le two (pw p (d+d)))
    (hF : Γ ⊢[PRAAx] le one F) (hR : Γ ⊢[PRAAx] lt R (pw (pw p (d+d)) F))
    (root : let q := pw p (d+d)
      Γ ⊢[PRAAx] coeffPower q F R S X (inertDegree p) ≐ coeffScale q F p U)
    (inv : let q := pw p (d+d)
      Γ ⊢[PRAAx] coeffMul q F R S U V ≐ coeffUnit q F R S)
    (high : Γ ⊢[PRAAx] lt p j) (hd : Γ ⊢[PRAAx] le j d)
    (row : Γ ⊢[PRAAx] projectedLogRow (pw p (d+d)) p F R S X (pred (pw p two)) y j A) :
    let q := pw p (d+d)
    let Z := logCorrection q p F R S X V y j A
    let B := translatedSlopeTarget q p F R S X (pred (pw p two)) y j
    Γ ⊢[PRAAx] coeffScale q F (inst2 derivativeWeight j p)
        (coeffMul q F R S (coeffPower q F R S X (p+one)) Z) ≐ B ⋏
      coeffScale p F one Z ≐ coeffScale p F one A := by
  intro q Z B
  have hj := le_trans hp.andE₁ (le_of_lt high)
  have nz := Order.ne_symm (Common.ne_of_lt (Common.one_le_monus_of_lt p j high))
  have choice : Γ ⊢[PRAAx] Z ≐ parameterCorrection q p F R S (inertDegree p) (p+one) X V
      (inst2 derivativeWeight j p) A B := select_zero _ _ _ (eqb_of_ne nz)
  have pos : Γ ⊢[PRAAx] le one (pred j) := by
    have e := Common.pos_of_one_le (le_trans Common.one_le_two hj)
    ipra_le! with [hj,e]
  have small := lt_congr (congrMul (derivative_weight_mul p j hj).eqSymm (.eqRefl _)) (.eqRefl _)
    (consecutive_scaled_lt p d j h₃ hj hd)
  ipra_rw [choice] using [subst_coeffScale,subst_coeffMul]
  exact parameter_correction p (d+d) F R S (inertDegree p) (p+one) X U V
    (inst2 derivativeWeight j p) (p * pred j) A B hp hq hF hR (inert_width p hp) root inv
    (derivative_weight_pos _ _ hp hj) (Common.one_le_mul _ _ (le_trans Common.one_le_two hp.andE₁) pos)
    small (translated_slope_target_reduced _ _ _ _ _ _ _ _ _ (le_trans Common.one_le_two hq)) row

#print axioms translated_slope_low
#print axioms log_correction_low
#print axioms log_correction_high

end LeanProofs.IPRA.Algebra.DividedPowers.Cleared
