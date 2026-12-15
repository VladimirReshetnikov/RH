import IPRADerivations.Algebra.DividedPowers.SepticSquareTwist
import IPRADerivations.Algebra.DividedPowers.FilteredLogHistory

/-! # The logarithmic equation and twist at one quartic parameter

The change of coordinate is available at every value of u. Specialize it
to the value selected for the integral twist. Both equations use the same
curve, the same X and the same precision. The reduction retains every
coordinate and reads the derivative of order p−1 directly. -/

set_option autoImplicit false
set_option maxHeartbeats 2100000
set_option maxRecDepth 7400

namespace LeanProofs.IPRA.Algebra.DividedPowers.Cleared

open_ipra
open LeanProofs.IPRA.Algebra.FiniteSeries
open LeanProofs.IPRA.Algebra.FiniteAlgebra (doubled_degree residueRelation)
open LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic (primePowerInverse)
open LeanProofs.IPRA.AnalyticNumberTheory.ExponentialScales (inertDegree inert_degree)
open LeanProofs.IPRA.Foundations.NumeralPrimes (num_prime num_le)
open TableRing
open Coefficients MonicCoefficients
open LeanProofs.IPRA.PTm (num)

variable [Coefficients] [ModularCoefficients] [MonicCoefficients] [CoordinateCoefficients]
  [PackedMonicCoefficients] {n : ℕ} {Γ : List (Fm PTm n)}

theorem septic_square_log {p₀ : ℕ} (hp : p₀.Prime)
    (residue : p₀ % 28 = 5 ∨ p₀ % 28 = 13 ∨ p₀ % 28 = 17) :
    let p := (num p₀ : PTm n)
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
      let Y := dividedParameter q p F d
        (shiftRescale q F T t (succ d) X (curveParameter p k F D T t d a))
      let U := coeffScale q F u (coeffUnit q F T t)
      let r := residueRelation q p F T
      let L := linearFrobeniusSeries p F r zero d (coeffUnit p F r zero) two
      let H := curveHistory q F T t a (coeffZero q F) d
      let C := coeffScale p F one (inst2 readX (pred p) H)
      ∃ β z g E : PTm n,
        let h := quadraticWeight q F p β
        Γ ⊢[PRAAx] filteredParameterEquation p d F D T t a X ⋏
          (septicWeightEquation p k F T t a h ⋏ coeffScale q F one h ≐ h) ⋏
          squareIntegralTwist p k F T t d z g (curveSeries p k F T t X d a h) ⋏
          projectedLogSecond p k F T t X d a (projectedLogSeries p d F T t U Y a E) ⋏
          projectJet p F (succ d) (projectedLogSeries p d F T t U Y a E) ≐
            jetAct p F r zero (succ d) C (jetPower p F r zero (succ d) L (succ p)) := by
  intro p D F
  letI : UnitReduction := ⟨monic_unit_action⟩
  obtain ⟨b, hb, twist⟩ := septic_square_twist (Γ := Γ) hp residue
  obtain ⟨_, _, motion⟩ := septic_square_motion (Γ := Γ) hp residue
  refine ⟨b, hb, ?_⟩
  intro d s t hd k q u δ T a X Y U r L H C
  have prime := num_prime (Γ := Γ) hp
  have hk := le_trans hd (le_add_right d d)
  have hq := le_trans prime.andE₁ (le_base_pw hk)
  have hD := inert_degree p prime.andE₁
  have hJ := le_trans Common.one_le_two (doubled_degree D (le_trans Common.one_le_two hD))
  have hF := le_trans Common.one_le_two (doubled_degree (two*D) hJ)
  have ht := fourth_relation_lt q p D s u δ (le_trans Common.one_le_two hq)
  have three : Γ ⊢[PRAAx] le (succ two) p := num_le (a := 3) (b := p₀) (by omega)
  obtain ⟨β, z, g, data⟩ := twist d s t hd
  obtain ⟨E, _, change⟩ := motion d s t u hd
  have eq := data.andE₁
  have rows := projected_log_second p d F T t X U Y a _ E prime three hd hF ht
    (fourth_parameter_power q p D s t u δ hq hD) eq.andE₁ eq.andE₂.andE₁
    change.andE₂.andE₂.andE₁ change.andE₂.andE₂.andE₂ change.andE₁
  have proj := filtered_log_history p d F T t X U a E prime hd hF ht
    change.andE₂.andE₂.andE₁ change.andE₂.andE₂.andE₂ eq
  exact ⟨β, z, g, E, .andI eq (.andI data.andE₂.andE₁ (.andI data.andE₂.andE₂ (.andI rows proj)))⟩

#print axioms septic_square_log

end LeanProofs.IPRA.Algebra.DividedPowers.Cleared
