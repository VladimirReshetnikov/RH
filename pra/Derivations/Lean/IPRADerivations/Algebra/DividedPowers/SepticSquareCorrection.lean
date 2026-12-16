import IPRADerivations.Algebra.DividedPowers.SepticSquareLog
import IPRADerivations.Algebra.DividedPowers.LogCorrectionProgram
import IPRADerivations.Algebra.FiniteSeries.QuadraticFrobenius

/-! # Exact correction and integral twist at the quartic primes

A single program works through order d. It matches the slope before
projection, preserves all 4(p²−1) residue coordinates and uses the
same quadratic coefficient as the integral twist. -/

set_option autoImplicit false
set_option maxHeartbeats 2850000
set_option maxRecDepth 7400

namespace LeanProofs.IPRA.Algebra.DividedPowers.Cleared

open_ipra
open LeanProofs.IPRA.AnalyticNumberTheory.Primes (prime)
open LeanProofs.IPRA.Algebra.PolynomialWords (septicSquareClass septic_square_conditions_at)
open LeanProofs.IPRA.Algebra.FiniteSeries
open LeanProofs.IPRA.Algebra.FiniteAlgebra (doubled_degree residueRelation residue_relation_lt)
open LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic (primePowerInverse prime_power_inverse)
open LeanProofs.IPRA.AnalyticNumberTheory.ExponentialScales (inertDegree inert_degree)
open TableRing
open Coefficients MonicCoefficients
open LeanProofs.IPRA.PTm (num)

variable [Coefficients] [ModularCoefficients] [MonicCoefficients] [CoordinateCoefficients]
  [PackedMonicCoefficients] {n : ℕ} {Γ : List (Fm PTm n)}

theorem septic_square_correction (p : PTm n) (prime : Γ ⊢[PRAAx] prime p)
    (residue : Γ ⊢[PRAAx] septicSquareClass p) (action : QuarticAction Γ p) :
    let D := inertDegree p
    let F := two*(two*D)
    ∃ b : PTm n, (Γ ⊢[PRAAx] neg (rem b p ≐ zero)) ∧
      ∀ (d s t : PTm n), (Γ ⊢[PRAAx] le one d) →
      let k := d+d
      let q := pw p k
      let u := pred q * primePowerInverse p k b
      let δ := pred q * num 63
      let T := fourthRelation q p D s u δ
      let a := TableRing.monicFourthRoot p k D s t u δ
      let X := fourthParameter q p D s t u δ
      let U := coeffScale q F u (coeffUnit q F T t)
      let V := coeffScale q F (pred q * b) (coeffUnit q F T t)
      let r := residueRelation q p F T
      let H := curveHistory q F T t a (coeffZero q F) d
      let C := coeffScale p F one (inst2 readX (pred p) H)
      ∃ β z g x : PTm n,
        let h := quadraticWeight q F p β
        Γ ⊢[PRAAx] coeffPower q F T t X D ≐ coeffScale q F p U ⋏
          coeffMul q F T t U V ≐ coeffUnit q F T t ⋏
          (septicWeightEquation p k F T t a h ⋏ coeffScale q F one h ≐ h) ⋏
          squareIntegralTwist p k F T t d z g (curveSeries p k F T t X d a h) ⋏
          correctionOrder logProgram q F x ⋏
          slopeRows logProgram p k F T t X d a h (pred (pw p two)) x ⋏
          projectedTable logProgram p F d x (inertSeries p F r zero d C (coeffUnit p F r zero)) := by
  intro D F
  obtain ⟨b, hb, logs⟩ := septic_square_log p prime residue action
  refine ⟨b, hb, ?_⟩
  intro d s t hd k q u δ T a X U V r H C
  have hk := le_trans hd (le_add_right d d)
  have hq := le_trans prime.andE₁ (le_base_pw hk)
  have hD := inert_degree p prime.andE₁
  have hJ := le_trans Common.one_le_two (doubled_degree D (le_trans Common.one_le_two hD))
  have hF := le_trans Common.one_le_two (doubled_degree (two*D) hJ)
  have ht := fourth_relation_lt q p D s u δ (le_trans Common.one_le_two hq)
  have mod4 := (septic_square_conditions_at prime residue).andE₁
  have three := le_of_lt
    (LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic.quarter_prime_bounds p prime mod4).andE₂
  have pos := le_trans Common.one_le_two hq
  have root := fourth_parameter_power q p D s t u δ hq hD
  have inv : Γ ⊢[PRAAx] coeffMul q F T t U V ≐ coeffUnit q F T t := by
    have pair := scalar_unit_inverse q F T t _ _ hq hF ht (prime_power_inverse p k b prime hk hb)
    refine (mul_pair_congr _ _ _ _ (scale_mul _ _ _ _ _ pos).eqSymm
      (scale_mul _ _ _ _ _ pos).eqSymm).eqTrans ?_
    exact (coeff_mul_comm _ _ _ _ _ _ pos hF).eqTrans (coeff_opposite_units _ _ _ _ _ _ pos hF pair)
  obtain ⟨β, z, g, E, data⟩ := logs d s t hd
  let h := quadraticWeight q F p β
  let Y := dividedParameter q p F d
    (shiftRescale q F T t (succ d) X (curveParameter p k F D T t d a))
  let L := projectedLogSeries p d F T t U Y a E
  let x := logCode q p F T t X V (slopeData p k F T t d a h) L
  have high := data.andE₂.andE₂.andE₂
  have va := inert_series_vanish p F r zero d C (coeffUnit p F r zero) prime hF
    (residue_relation_lt q p F T (le_trans Common.one_le_two prime.andE₁))
  have prog := log_correction_program p d F T t X U V a h L _ prime three hq hF ht root inv
    high.andE₁ high.andE₂ va
  exact ⟨β, z, g, x, .andI root (.andI inv (.andI data.andE₂.andE₁ (.andI data.andE₂.andE₂.andE₁ prog)))⟩

#print axioms septic_square_correction

end LeanProofs.IPRA.Algebra.DividedPowers.Cleared
