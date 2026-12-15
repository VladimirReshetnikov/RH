import IPRADerivations.Algebra.DividedPowers.MonicSquareAction
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullCouplingThetaInertInput

/-! # The base action in the inert criterion from an integral model

Choose the sign first. The weighted relation and its projection
homomorphism are then determined at every precision. A realization
of the model in this quotient suffices for the action at p. -/

set_option autoImplicit false
set_option maxHeartbeats 2100000
set_option maxRecDepth 7400

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.LiftSubst.Theta

open_ipra
open LeanProofs.IPRA.Algebra.FiniteSeries
open LeanProofs.IPRA.Algebra.DividedPowers
open Cleared (exists_weighted_square_action scalarCurveAction)
open TableRing RationalMap
open LeanProofs.IPRA.PTm (num)
open Primes (prime)
open ModularArithmetic (primePowerInverse)
open TerminalJetExponential (inertDegree)

variable {n : ℕ} {Γ : List (Fm PTm n)}

theorem inert_model_action {L M K : Type*} [CommRing L] [IsDomain L]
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
      let hD := le_trans Common.one_le_two (MonicBasis.inert_degree p hp.andE₁)
      let hR := weighted_root_lt q p D u (le_trans Common.one_le_two hq) hD
      let ctx : TableContext Γ := ⟨q,D,R,S,d,hq,hD,hR⟩
      ∀ φ : L →+* Carrier ctx, φ v = constantTable ctx a →
        ∃ f : PTm n, Γ ⊢[PRAAx] scalarCurveAction p (d+d) D D R S d a (actionScalar q D R S p) b f :=
  exists_weighted_square_action ρ kernel first aux prime₀ degree twoUnit nz good top p hp modulus odd

#print axioms inert_model_action

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.LiftSubst.Theta
