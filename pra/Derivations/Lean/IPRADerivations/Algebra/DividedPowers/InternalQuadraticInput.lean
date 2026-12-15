import IPRADerivations.Algebra.DividedPowers.DescendedActionInput
import IPRADerivations.Algebra.FiniteSeries.IdentityRetraction
import IPRADerivations.Algebra.FiniteSeries.PackedMonicProjection
import IPRADerivations.Algebra.FiniteSeries.QuadraticSeeds

/-! # A full input test from two actions in one coefficient algebra

Choose a primitive residue speed using the quadratic field.
The identity retraction suffices for the lifted orbit. -/

set_option autoImplicit false
set_option maxHeartbeats 1900000
set_option maxRecDepth 7400

namespace LeanProofs.IPRA.Algebra.DividedPowers.Cleared

open_ipra
open LeanProofs.IPRA.Algebra.FiniteSeries
open LeanProofs.IPRA.Algebra.FiniteAlgebra (residueRelation residue_relation_lt)
open LeanProofs.IPRA.Algebra.PolynomialWords (noRoot)
open LeanProofs.IPRA.AnalyticNumberTheory
open Primes (prime)
open ModularArithmetic (primePowerInverse base_divides_power)
open ExponentialScales (inertDegree)
open Coefficients PackedMonicCoefficients OrdinaryRing

variable [Coefficients] [ModularCoefficients] [MonicCoefficients] [CoordinateCoefficients]
  [PackedMonicCoefficients] {n : ℕ} {Γ : List (Fm PTm n)}

theorem internal_quadratic_input (p d D R S a b δ α g f : PTm n)
    (hp : Γ ⊢[PRAAx] prime p) (hd : Γ ⊢[PRAAx] le one d)
    (hD : Γ ⊢[PRAAx] le one D) (hR : Γ ⊢[PRAAx] lt R (pw (pw p (d+d)) D))
    (miss : Γ ⊢[PRAAx] noRoot p δ)
    (fixed : let q := pw p (d+d)
      Γ ⊢[PRAAx] coeffMul q D R S (coeffUnit q D R S) α ≐ α)
    (square : let q := pw p (d+d)
      Γ ⊢[PRAAx] coeffMul q D R S α α ≐ coeffScale q D (pred q) (coeffScalar q D R S δ))
    (sym : let q := pw p (d+d)
      let Y := translatedCoordinate p (d+d) D R S d a
      Γ ⊢[PRAAx] jetRescale q D R S (succ d) α Y ≐ evalJet q D R S d (succ d) Y g)
    (act : let q := pw p (d+d)
      let U := residueRelation q p D R
      Γ ⊢[PRAAx] projectedCurveAction p (d+d) D (inertDegree p) D R S U zero d a
        (coeffScalar q D R S p) b f) :
    ∃ E H : PTm n, Γ ⊢[PRAAx] filteredCurveInput p d D (inertDegree p) R S a b E H := by
  let q := pw p (d+d)
  have hk := le_trans hd (le_add_right d d)
  have hq := le_trans hp.andE₁ (le_base_pw hk)
  have seeds := quadratic_seeds hp hk hD hR miss fixed square
  have maps := identity_split_linear q D R S zero zero hD hR
  have hom := full_hom q p D R S zero hq hp.andE₁ (base_divides_power _ _ hp.andE₁ hk) hD hR
  have order := seeds.andE₂.andE₂
  have lift := order.andE₂.andE₂
  exact descended_action_input (var 0) (var 0) p d D R S _ zero a b D R S zero zero _ _ α _ _ g f
    hp hd hD hR (residue_relation_lt _ _ _ _ (le_trans Common.one_le_two hp.andE₁)) hom
    order.andE₁ seeds.andE₁ seeds.andE₂.andE₁
    (.andI maps.andE₁ (.andI maps.andE₂ (.andI lift.andE₁ (.andI lift.andE₂ (.andI sym act)))))

#print axioms internal_quadratic_input

end LeanProofs.IPRA.Algebra.DividedPowers.Cleared
