import IPRADerivations.Algebra.DividedPowers.SepticSquareSeries
import IPRADerivations.Algebra.DividedPowers.SepticSquareCorrection
import IPRADerivations.Algebra.DividedPowers.SepticSquareOrbit
import IPRADerivations.Algebra.DividedPowers.TranslatedCorrectionIndex

/-! # The quartic correction index in the full coefficient algebra

Separate the curve calculation from its uses in a network. A single
choice of multiplier works at every positive order. The projected table
and the divisibility assertion use the same correction program. -/

set_option autoImplicit false
set_option maxHeartbeats 2600000
set_option maxRecDepth 8000

namespace LeanProofs.IPRA.Algebra.DividedPowers.Cleared

open_ipra
open LeanProofs.IPRA.AnalyticNumberTheory
open LeanProofs.IPRA.Algebra.PolynomialWords (noRoot)
open LeanProofs.IPRA.Algebra.FiniteSeries
open LeanProofs.IPRA.Algebra.FiniteAlgebra (doubled_degree residueRelation)
open LeanProofs.IPRA.AnalyticNumberTheory.ExponentialScales (inertDegree inert_degree)
open LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic (primePowerInverse)
open LeanProofs.IPRA.Foundations.NumeralPrimes (num_prime)
open LeanProofs.IPRA.PTm (num)
open Coefficients MonicCoefficients

variable [Coefficients] [ModularCoefficients] [MonicCoefficients] [CoordinateCoefficients]
  [UnitReduction] [PackedMonicCoefficients] {n : ℕ} {Γ : List (Fm PTm n)}

/-- Divisibility is tested on the curve in the full extension, before returning
the Taylor coefficients to the base. -/
def squareIndex (p d s t u β x : PTm n) :=
  let D := inertDegree p
  let F := two*(two*D)
  let k := d+d
  let q := pw p k
  let δ := pred q * num 63
  let P := fourthRelation q p D s u δ
  let X := MonicCoefficients.fourthParameter q p D s t u δ
  let a := TableRing.monicFourthRoot p k D s t u δ
  let Y := curveSeries p k F P t X d a (TableRing.quadraticWeight q F p β)
  septicWeightEquation p k F P t a (TableRing.quadraticWeight q F p β) ⋏
    correctionOrder logProgram q F x ⋏
    indexDivisible p F (succ d) (correctedSeries logProgram p k F P t X d Y x)

theorem septic_square_index {p₀ : ℕ} (hp : p₀.Prime)
    (residue : p₀ % 28 = 5 ∨ p₀ % 28 = 13 ∨ p₀ % 28 = 17) :
    let p := (num p₀ : PTm n)
    let D := inertDegree p
    let F := two*(two*D)
    ∃ m : PTm n, (Γ ⊢[PRAAx] neg (rem m p ≐ zero)) ∧
      ∀ (d s t : PTm n), (Γ ⊢[PRAAx] le one d) →
      let k := d+d
      let q := pw p k
      let u := pred q * primePowerInverse p k m
      let δ := pred q * num 63
      let P := fourthRelation q p D s u δ
      let A := TableRing.monicFourthRoot p k D s t u δ
      let H := curveHistory q F P t A (coeffZero q F) d
      let C := coeffScale p F one (inst2 readX (pred p) H)
      let X := MonicCoefficients.fourthParameter q p D s t u δ
      let U := coeffScale q F u (coeffUnit q F P t)
      let V := coeffScale q F (pred q * m) (coeffUnit q F P t)
      ∃ Z x β : PTm n, (Γ ⊢[PRAAx] orbitSeed p k F P t Z D) ∧
        (Γ ⊢[PRAAx] squareIndex p d s t u β x) ∧
        (Γ ⊢[PRAAx] coeffPower q F P t X D ≐ coeffScale q F p U) ∧
        (Γ ⊢[PRAAx] coeffMul q F P t U V ≐ coeffUnit q F P t) ∧
        (Γ ⊢[PRAAx] projectedTable logProgram p F d x (inertSeries p F (residueRelation q p F P)
          zero d C (coeffUnit p F (residueRelation q p F P) zero))) := by
  intro p D F
  obtain ⟨m, hm, cor⟩ := septic_square_correction (Γ := Γ) hp residue
  refine ⟨m, hm, ?_⟩
  intro d s t hd k q u δ P A H C X U V
  have prime := num_prime (Γ := Γ) hp
  have hk := le_trans hd (le_add_right d d)
  have hq := le_trans prime.andE₁ (le_base_pw hk)
  have hD := inert_degree p prime.andE₁
  have hJ := le_trans Common.one_le_two (doubled_degree D (le_trans Common.one_le_two hD))
  have hF := le_trans Common.one_le_two (doubled_degree (two*D) hJ)
  have ht := fourth_relation_lt q p D s u δ (le_trans Common.one_le_two hq)
  obtain ⟨Z, orbit⟩ := septic_square_orbit hp residue k s t u hk
  obtain ⟨β, z₀, g, x, tests⟩ := cor d s t hd
  have twist := tests.andE₂.andE₂.andE₂.andE₁
  have rows := tests.andE₂.andE₂.andE₂.andE₂
  have div := internal_correction_index logProgram p F P t
    (MonicCoefficients.fourthParameter q p D s t u δ) d A (TableRing.quadraticWeight q F p β) z₀ g x
    prime hd hF ht rows.andE₁ rows.andE₂.andE₁ twist
  exact ⟨Z, x, β, orbit, .andI tests.andE₂.andE₂.andE₁.andE₁ (.andI rows.andE₁ div),
    tests.andE₁, tests.andE₂.andE₁, rows.andE₂.andE₂⟩

omit [UnitReduction] [PackedMonicCoefficients] in
theorem septic_square_index_rescale (p : PTm n) (prime : Γ ⊢[PRAAx] Primes.prime p)
    (mod4 : Γ ⊢[PRAAx] rem p (num 4) ≐ one) (ns : Γ ⊢[PRAAx] noRoot p (num 7))
    (d s t u β x : PTm n) (hd : Γ ⊢[PRAAx] le one d)
    (index : Γ ⊢[PRAAx] squareIndex p d s t u β x) :
    let D := inertDegree p
    let F := two*(two*D)
    let k := d+d
    let q := pw p k
    let δ := pred q * num 63
    let P := fourthRelation q p D s u δ
    let X := fourthParameter q p D s t u δ
    let A := TableRing.monicFourthRoot p k D s t u δ
    let Y := curveSeries p k F P t X d A (TableRing.quadraticWeight q F p β)
    let E := scaledRationalSeries p k F P t X d (septicRationalSeries d)
    ∃ v : PTm n,
      let w := coeffScale q F (primePowerInverse p k (num 28)) (coeffPower q F P t v (num 3))
      Γ ⊢[PRAAx] coeffPower q F P t v (num 4) ≐ coeffScale q F (num 28) (coeffUnit q F P t) ⋏
        coeffMul q F P t w v ≐ coeffUnit q F P t ⋏
        jetRescale q F P t (succ d) v Y ≐ E := by
  intro D F k q δ P X A Y E
  have hk := le_trans hd (le_add_right d d)
  have hq := le_trans prime.andE₁ (le_base_pw hk)
  have hD := inert_degree p prime.andE₁
  have hJ := le_trans Common.one_le_two (doubled_degree D (le_trans Common.one_le_two hD))
  have hF := le_trans Common.one_le_two (doubled_degree (two*D) hJ)
  have ht := fourth_relation_lt q p D s u δ (le_trans Common.one_le_two hq)
  have bounds := ModularArithmetic.quarter_prime_bounds p prime mod4
  have three := ModularArithmetic.not_dvd_of_lt
    (LeanProofs.IPRA.Foundations.NumeralPrimes.num_le (a := 1) (b := 3) (by decide)) bounds.andE₂
  have seven := PolynomialWords.noRoot_not_dvd (le_trans Common.one_le_two prime.andE₁) ns
  have root := (TableRing.septic_extension_tangent p k D s t u d prime hk hD bounds.andE₁ three seven).1
  exact septic_square_series p prime mod4 ns k F P t X d A _ hk hd hF ht index.andE₁ root

#print axioms septic_square_index_rescale
#print axioms septic_square_index

end LeanProofs.IPRA.Algebra.DividedPowers.Cleared
