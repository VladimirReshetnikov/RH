import IPRADerivations.Algebra.DividedPowers.SignedSquareAction
import IPRADerivations.Algebra.FiniteSeries.PackedMonicProjection
import IPRADerivations.AnalyticNumberTheory.ArithmeticFunctions.Factorization.ExponentialScales
import IPRADerivations.Algebra.PolynomialWords.WeightedBinomial

/-! # The signed square action in monic coefficient rings

Full reduction retains the relation and allows extra coefficients.
For X^(p²−1) = pu the relation reduces to zero, so the action
specializes to the truncated polynomial algebra. -/

set_option autoImplicit false
set_option maxHeartbeats 2100000
set_option maxRecDepth 7400

namespace LeanProofs.IPRA.Algebra.DividedPowers.Cleared

open_ipra
open LeanProofs.IPRA.Algebra.FiniteSeries
open LeanProofs.IPRA.Algebra.FiniteAlgebra (residueRelation residue_relation_lt)
open LeanProofs.IPRA.Algebra.PolynomialWords (weightedRoot weighted_root_lt weighted_root_low)
open LeanProofs.IPRA.AnalyticNumberTheory
open Primes (prime)
open ModularArithmetic (primePowerInverse base_divides_power)
open ExponentialScales (inertDegree inert_degree inert_square)
open Coefficients PackedMonicCoefficients TableRing RationalMap
open LeanProofs.IPRA.PTm (num)

variable [Coefficients] [ModularCoefficients] [MonicCoefficients] [CoordinateCoefficients]
  [PackedMonicCoefficients] {n : ℕ} {Γ : List (Fm PTm n)}

theorem exists_full_square_action {L M K : Type*} [CommRing L] [IsDomain L]
    [CommRing M] [IsDomain M] [CharZero M]
    [IsIntegrallyClosed L] [CommRing K] [IsDomain K] {p₀ r : ℕ} [CharP K p₀]
    {v : L} {V P : Polynomial L}
    (ρ : L →+* K) (kernel : ∀ x, ρ x = 0 → (p₀ : L) ∣ x)
    (first : OddCoordinate v (p₀ : L) V P r) (aux : InertTangent M v ρ p₀)
    (prime₀ : p₀.Prime) (degree : 2*r+1 = p₀*p₀)
    (twoUnit : IsUnit (2 : L)) (nz : (p₀ : L) ≠ 0)
    (good : IsUnit ((ρ v)^4 - 64))
    (top : V.coeff (p₀*p₀) = 1)
    (p : PTm n) (hp : Γ ⊢[PRAAx] prime p) (modulus : Γ ⊢[PRAAx] num p₀ ≐ p)
    (odd : Γ ⊢[PRAAx] rem p two ≐ one) :
    ∃ b : PTm n, (Γ ⊢[PRAAx] neg (rem b p ≐ zero)) ∧
      ∀ (k D R S d a : PTm n)
        (hq : Γ ⊢[PRAAx] le two (pw p k))
        (hD : Γ ⊢[PRAAx] le one D) (hR : Γ ⊢[PRAAx] lt R (pw (pw p k) D))
        (_hd : Γ ⊢[PRAAx] le one d) (_hk : Γ ⊢[PRAAx] le one k),
      let q := pw p k
      let c : TableContext Γ := ⟨q,D,R,S,d,hq,hD,hR⟩
      let z := coeffScalar q D R S p
      let U := residueRelation q p D R
      ∀ φ : L →+* Carrier c, φ v = constantTable c a →
        ∃ f : PTm n, Γ ⊢[PRAAx] projectedCurveAction p k D (inertDegree p) D R S U zero d a z b f := by
  obtain ⟨b, hb, action⟩ := exists_signed_square_action ρ kernel first aux prime₀ degree
    twoUnit nz good top p hp modulus odd
  refine ⟨b, hb, ?_⟩
  intro k D R S d a hq hD hR hd hk q c z U
  exact action k D (inertDegree p) R S U zero d a hq hD hR hd hk
    (residue_relation_lt _ _ _ _ (le_trans Common.one_le_two hp.andE₁)) (inert_square p hp)
    (full_hom q p D R S zero hq hp.andE₁ (base_divides_power p k hp.andE₁ hk) hD hR)

theorem exists_weighted_square_action {L M K : Type*} [CommRing L] [IsDomain L]
    [CommRing M] [IsDomain M] [CharZero M]
    [IsIntegrallyClosed L] [CommRing K] [IsDomain K] {p₀ r : ℕ} [CharP K p₀]
    {v : L} {V P : Polynomial L}
    (ρ : L →+* K) (kernel : ∀ x, ρ x = 0 → (p₀ : L) ∣ x)
    (first : OddCoordinate v (p₀ : L) V P r) (aux : InertTangent M v ρ p₀)
    (prime₀ : p₀.Prime) (degree : 2*r+1 = p₀*p₀)
    (twoUnit : IsUnit (2 : L)) (nz : (p₀ : L) ≠ 0)
    (good : IsUnit ((ρ v)^4 - 64))
    (top : V.coeff (p₀*p₀) = 1)
    (p : PTm n) (hp : Γ ⊢[PRAAx] prime p) (modulus : Γ ⊢[PRAAx] num p₀ ≐ p)
    (odd : Γ ⊢[PRAAx] rem p two ≐ one) :
    ∃ b : PTm n, (Γ ⊢[PRAAx] neg (rem b p ≐ zero)) ∧
      ∀ (d S a : PTm n) (hd : Γ ⊢[PRAAx] le one d),
      let q := pw p (d+d)
      let j := primePowerInverse p (d+d) b
      let D := inertDegree p
      let u := pred q * j
      let R := weightedRoot q p u
      let hq := le_trans hp.andE₁ (le_base_pw (le_trans hd (le_add_right d d)))
      let hD := le_trans Common.one_le_two (inert_degree p hp.andE₁)
      let hR := weighted_root_lt q p D u (le_trans Common.one_le_two hq) hD
      let ctx : TableContext Γ := ⟨q,D,R,S,d,hq,hD,hR⟩
      ∀ φ : L →+* Carrier ctx, φ v = constantTable ctx a →
        ∃ f : PTm n, Γ ⊢[PRAAx] scalarCurveAction p (d+d) D D R S d a (coeffScalar q D R S p) b f := by
  obtain ⟨b, hb, action⟩ := exists_signed_square_action ρ kernel first aux prime₀ degree
    twoUnit nz good top p hp modulus odd
  refine ⟨b, hb, ?_⟩
  intro d S a hd q j D u R hq hD hR ctx
  have hk := le_trans hd (le_add_right d d)
  have div := base_divides_power p (d+d) hp.andE₁ hk
  have pos := le_trans Common.one_le_two hp.andE₁
  exact action (d+d) D D R S zero zero d a hq hD hR hd hk (pw_one_le pos D) (inert_square p hp)
    (projection_hom p q D D R S zero hp.andE₁ hq div hD (le_refl D) hR
      (weighted_root_low q p D u pos (le_trans Common.one_le_two hq) div))

#print axioms exists_full_square_action
#print axioms exists_weighted_square_action

end LeanProofs.IPRA.Algebra.DividedPowers.Cleared
