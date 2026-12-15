import IPRADerivations.Algebra.DividedPowers.SepticUnramifiedModel
import IPRADerivations.Algebra.DividedPowers.PolynomialResidueUnit
import IPRADerivations.Algebra.DividedPowers.MonicSquareAction
import IPRADerivations.Algebra.DividedPowers.KummerCoordinate
import IPRADerivations.Foundations.NumeralParity

/-! # A signed action for any fourth root of 63 in the monic table ring

For each prime in the three quartic classes the sign is chosen
before the precision, the monic relation and the root. All
coordinates are retained under projection. -/

set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option maxRecDepth 7400

namespace LeanProofs.IPRA.Algebra.DividedPowers.Cleared

open_ipra
open LeanProofs.IPRA.Algebra.FiniteSeries
open LeanProofs.IPRA.Algebra.FiniteAlgebra (residueRelation)
open LeanProofs.IPRA.AnalyticNumberTheory.ExponentialScales (inertDegree inert_degree)
open LeanProofs.IPRA.Foundations.NumeralPrimes (num_prime num_odd_of_square num_odd not_dvd_num)
open LeanProofs.IPRA.Algebra.FiniteAlgebra (doubled_degree)
open MonicCoefficients
open Coefficients TableRing RationalMap
open LeanProofs.IPRA.PTm (num)

variable [Coefficients] [ModularCoefficients] [MonicCoefficients] [CoordinateCoefficients]
  [PackedMonicCoefficients] {n : ℕ} {Γ : List (Fm PTm n)}

theorem septic_square_action {p₀ : ℕ} (hp : p₀.Prime) (mod4 : p₀ % 4 = 1)
    (ns : ¬ IsSquare (-7 : ZMod p₀)) :
    let p := (num p₀ : PTm n)
    ∃ b : PTm n, (Γ ⊢[PRAAx] neg (rem b p ≐ zero)) ∧
      ∀ (k D R S d a : PTm n)
        (hq : Γ ⊢[PRAAx] le two (pw p k))
        (hD : Γ ⊢[PRAAx] le one D) (hR : Γ ⊢[PRAAx] lt R (pw (pw p k) D))
        (_hd : Γ ⊢[PRAAx] le one d) (_hk : Γ ⊢[PRAAx] le one k),
      let q := pw p k
      let c : TableContext Γ := ⟨q,D,R,S,d,hq,hD,hR⟩
      let z := coeffScalar q D R S p
      let U := residueRelation q p D R
      constantTable c a ^ 4 = 63 →
        ∃ f : PTm n, Γ ⊢[PRAAx] projectedCurveAction p k D (inertDegree p) D R S U zero d a z b f := by
  intro p
  obtain ⟨K, field, ch, L, ringL, dom, char, normal, χ, v, kernel, twoUnit, good, aux, lift⟩ :=
    septic_unramified_model hp mod4 ns
  obtain ⟨r, V, P, degree, first, top⟩ := Kummer.prime_multiplication χ hp twoUnit good
  have smooth : IsUnit ((χ v)^4 - 64) := by simpa only [map_sub, map_pow, map_ofNat] using good.map χ
  obtain ⟨b, hb, act⟩ := exists_full_square_action (Γ := Γ) χ kernel first aux hp degree
    twoUnit (Nat.cast_ne_zero.mpr hp.ne_zero) smooth top p (num_prime hp) (.eqRefl _)
    (num_odd_of_square degree)
  refine ⟨b, hb, ?_⟩
  intro k D R S d a hq hD hR hd hk q c z U root
  obtain ⟨φ, base⟩ := lift (constantTable c a) root (polynomial_residue_unit c hp.two_le hk rfl hd a)
  exact act k D R S d a hq hD hR hd hk φ base

omit [PackedMonicCoefficients] in
theorem septic_extension_root {p₀ : ℕ} (hp : p₀.Prime)
    (residue : p₀ % 28 = 5 ∨ p₀ % 28 = 13 ∨ p₀ % 28 = 17)
    (k D s t u d : PTm n) (hk : Γ ⊢[PRAAx] le one k) (hD : Γ ⊢[PRAAx] le two D) :
    let p := (num p₀ : PTm n)
    let q := pw p k
    let δ := pred q * num 63
    let F := two*(two*D)
    let T := fourthRelation q p D s u δ
    let a := monicFourthRoot p k D s t u δ
    let hq := le_trans (num_prime hp).andE₁ (le_base_pw hk)
    let hJ := le_trans Common.one_le_two (doubled_degree D (le_trans Common.one_le_two hD))
    let hF := le_trans Common.one_le_two (doubled_degree (two*D) hJ)
    let ht := fourth_relation_lt q p D s u δ (le_trans Common.one_le_two hq)
    let c : TableContext Γ := ⟨q,F,T,t,d,hq,hF,ht⟩
    constantTable c a ^ 4 = 63 := by
  intro p
  have miss (j : ℕ) (hj : j.Prime) (ne : p₀ ≠ j) : Γ ⊢[PRAAx] neg (dvd p (num j)) :=
    .impI (not_dvd_num j p₀ hp.pos (mt Nat.dvd_of_mod_eq_zero
      (mt (Nat.prime_dvd_prime_iff_eq hp hj).mp ne)) (.eqRefl _) .hyp0)
  have prime := num_prime (Γ := Γ) hp
  exact (septic_extension_tangent p k D s t u d prime hk hD (num_odd (hp.odd_of_ne_two (by omega)))
    (miss 3 (by decide) (by omega)) (miss 7 (by decide) (by omega))).1

theorem septic_square_action_classes {p₀ : ℕ} (hp : p₀.Prime)
    (residue : p₀ % 28 = 5 ∨ p₀ % 28 = 13 ∨ p₀ % 28 = 17) :
    let p := (num p₀ : PTm n)
    let D := inertDegree p
    let F := two*(two*D)
    ∃ b : PTm n, (Γ ⊢[PRAAx] neg (rem b p ≐ zero)) ∧
      ∀ (k d s t u : PTm n), (Γ ⊢[PRAAx] le one k) → (Γ ⊢[PRAAx] le one d) →
      let q := pw p k
      let δ := pred q * num 63
      let T := fourthRelation q p D s u δ
      let U := residueRelation q p F T
      let a := monicFourthRoot p k D s t u δ
      ∃ f : PTm n, Γ ⊢[PRAAx] projectedCurveAction p k F D F T t U zero d a (coeffScalar q F T t p) b f := by
  intro p D F
  haveI : Fact p₀.Prime := ⟨hp⟩
  obtain ⟨mod4, ns⟩ := nonsquare_neg_seven_one.mpr residue
  obtain ⟨b, hb, act⟩ := septic_square_action (Γ := Γ) hp mod4 ns
  refine ⟨b, hb, ?_⟩
  intro k d s t u hk hd q δ T U a
  have prime := num_prime (Γ := Γ) hp
  have hq := le_trans prime.andE₁ (le_base_pw hk)
  have hD := inert_degree p prime.andE₁
  have hJ := le_trans Common.one_le_two (doubled_degree D (le_trans Common.one_le_two hD))
  have hF := le_trans Common.one_le_two (doubled_degree (two*D) hJ)
  have ht := fourth_relation_lt q p D s u δ (le_trans Common.one_le_two hq)
  exact act k F T t d a hq hF ht hd hk
    (septic_extension_root hp residue k D s t u d hk hD)

#print axioms septic_extension_root
#print axioms septic_square_action
#print axioms septic_square_action_classes

end LeanProofs.IPRA.Algebra.DividedPowers.Cleared
