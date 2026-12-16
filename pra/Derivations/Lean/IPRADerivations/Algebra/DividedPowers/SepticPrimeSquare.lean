import IPRADerivations.Algebra.DividedPowers.ProjectedPrimeSquare
import IPRADerivations.Algebra.DividedPowers.SepticSquareLeading
import IPRADerivations.Algebra.DividedPowers.ConstantPowerTest
import IPRADerivations.Algebra.DividedPowers.NumeralNorm
import IPRADerivations.Algebra.FiniteAlgebra.Monic.WeightedRootReduction
import IPRADerivations.Algebra.FiniteAlgebra.Monic.BasisProjection

/-! # The first half of `septicLeading` for a prime term

In the algebra `𝔽_p[x]/(x⁴ − 63)` of `septicLeading`, with parameter the
generator `x`, the multiplication series of a prime `p` in the classes
5, 13 and 17 modulo 28 vanishes below `p²`. This is the vanishing
conjunct of `scalarLeading` at the index `p²`.

Take the algebra of `x⁴ = 63` at precision `p^(p²+1)` with the
generator `x`, whose fourth power is `63`
(`weighted_root_power`). Its reduction modulo `p` is the algebra of
`x⁴ = 63` modulo `p` (`residue_weighted_root`), and the projected
generator is the generator (`project_basis`).
`projected_prime_square` applies. -/

set_option autoImplicit false
set_option maxHeartbeats 2400000
set_option maxRecDepth 7400

namespace LeanProofs.IPRA.Algebra.DividedPowers.Cleared

open_ipra
open LeanProofs.IPRA.Algebra.FiniteSeries
open LeanProofs.IPRA.Algebra
open LeanProofs.IPRA.AnalyticNumberTheory
open LeanProofs.IPRA.AnalyticNumberTheory.GRH
open LeanProofs.IPRA.Algebra.FiniteAlgebra (residueRelation residue_relation_lt residue_weighted_root project_basis)
open LeanProofs.IPRA.Algebra.FiniteAlgebra.MonicBasis (basis)
open LeanProofs.IPRA.Algebra.PolynomialWords (weightedRoot weighted_root_lt septicSquareClass
  septic_square_conditions_at)
open Primes (prime)
open Coefficients CoordinateCoefficients PackedMonicCoefficients MonicCoefficients
open OrdinaryRing TableRing
open LeanProofs.IPRA.PTm (num)
open LeanProofs.IPRA.Foundations.NumeralPrimes (num_le)

variable [Coefficients] [ModularCoefficients] [MonicCoefficients] [CoordinateCoefficients]
  [PackedMonicCoefficients] {n : ℕ} {Γ : List (Fm PTm n)}

/-- The multiplication series of a prime in the classes 5, 13, 17 modulo 28 vanishes below `p²`
in the algebra of `septicLeading`, at any length `d + 1 ≥ p²`. -/
theorem septic_prime_square_at (p d : PTm n) (hp : Γ ⊢[PRAAx] prime p)
    (residue : Γ ⊢[PRAAx] septicSquareClass p) (hd : Γ ⊢[PRAAx] le one d)
    (size : Γ ⊢[PRAAx] le (p * p) (succ d)) :
    let W := weightedRoot p (num 63) one
    Γ ⊢[PRAAx] jetVanish p (num 4) (succ d)
      (scalarAction p (num 4) W zero d (basis p (num 4) one) p) (p*p) := by
  intro W
  have tests := septic_square_conditions_at hp residue
  have h2 := hp.andE₁
  have pos := le_trans Common.one_le_two h2
  let k := succ d
  let q := pw p k
  let D : PTm n := num 4
  let R := weightedRoot q (num 63) one
  have hk : Γ ⊢[PRAAx] le one k := Common.one_le_succ d
  have hdk : Γ ⊢[PRAAx] lt d k := Common.lt_succ_of_le (le_refl d)
  have hq : Γ ⊢[PRAAx] le two q := le_trans h2 (le_base_pw hk)
  have qpos := le_trans Common.one_le_two hq
  have hD : Γ ⊢[PRAAx] le one D := num_le (a := 1) (b := 4) (by decide)
  have hD2 : Γ ⊢[PRAAx] le two D := num_le (a := 2) (b := 4) (by decide)
  have hR : Γ ⊢[PRAAx] lt R (pw q D) := weighted_root_lt q (num 63) D one qpos hD
  let c : TableContext Γ := ⟨q,D,R,zero,d,hq,hD,hR⟩
  let a := basis q D one
  have power := weighted_root_power q (num 63) D zero one hq hD2
  have root : constantTable c a ^ 4 = 63 := by
    have e := constant_table_congr c power
    rw [constant_table_power_num c a 4, constant_table_scale c, constant_table_scale c,
      constant_table_one, table_scalar_num c 63] at e
    rw [e]
    have one : tableScalar c (one : PTm n) = 1 := by
      change tableScalar c (num 1) = 1
      simpa using table_scalar_num c 1
    rw [one]
    ring
  have main := projected_prime_square p k D R zero d a hp tests.andE₁ tests.andE₂ hk hd hdk hD hR root size
  -- align the reduced algebra and parameter with those of `septicLeading`
  have factor : Γ ⊢[PRAAx] q ≐ p * pw p (pred k) :=
    (congrAp2 powF (Common.pos_of_one_le hk) (.eqRefl p)).eqTrans ((pw_succ p (pred k)).eqTrans (mul_comm _ _))
  have eqU : Γ ⊢[PRAAx] residueRelation q p D R ≐ W :=
    residue_weighted_root q p D (num 63) one (pw p (pred k)) pos qpos hD factor
  have eqA : Γ ⊢[PRAAx] inst2 projectBody a (pairT p D) ≐ basis p D one :=
    (project_body p D a).eqTrans (project_basis p q D D one h2 hq (le_refl _))
  dsimp only at main
  ipra_rw [eqU,eqA] at main using [subst_jetVanish,subst_scalarAction]
  exact main

/-- The case `d = p²`: the vanishing conjunct of `septicLeading p (p*p) b`. -/
theorem septic_prime_square (p : PTm n) (hp : Γ ⊢[PRAAx] prime p)
    (residue : Γ ⊢[PRAAx] septicSquareClass p) :
    let W := weightedRoot p (num 63) one
    Γ ⊢[PRAAx] jetVanish p (num 4) (succ (p*p))
      (scalarAction p (num 4) W zero (p*p) (basis p (num 4) one) p) (p*p) := by
  have pos := le_trans Common.one_le_two hp.andE₁
  exact septic_prime_square_at p (p*p) hp residue (Common.one_le_mul _ _ pos pos) (le_succ_self _)

#print axioms septic_prime_square_at
#print axioms septic_prime_square

end LeanProofs.IPRA.Algebra.DividedPowers.Cleared
