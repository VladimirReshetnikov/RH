import IPRADerivations.Algebra.DividedPowers.SignedSquareAction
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
open Cleared (exists_signed_square_action scalarCurveAction)
open TableRing RationalMap
open LeanProofs.IPRA.PTm (num)
open Primes (prime)
open ModularArithmetic (primePowerInverse prime_power_inverse)
open TerminalJetExponential (inertDegree inert_square)

variable {n : ℕ} {Γ : List (Fm PTm n)}

theorem inert_model_action {L K : Type*} [CommRing L] [IsDomain L]
    [IsIntegrallyClosed L] [CommRing K] [IsDomain K] {p₀ r e δ : ℕ} [CharP K p₀]
    {v y : L} {V P U Q : Polynomial L} {α : K}
    (ρ : L →+* K) (kernel : ∀ x, ρ x = 0 → (p₀ : L) ∣ x)
    (first : OddCoordinate v (p₀ : L) V P r) (second : OddCoordinate v y U Q e)
    (comm : CommuteCoordinates V P U Q r e)
    (prime₀ : p₀.Prime) (degree : 2*r+1 = p₀*p₀)
    (twoUnit : IsUnit (2 : L)) (nz : (p₀ : L) ≠ 0)
    (good : IsUnit ((ρ v)^4 - 64)) (mixed : ρ y = 2 + α)
    (square : α^2 = -(δ : K)) (nonsquare : ¬ IsSquare (-(δ : ZMod p₀)))
    (ne : ρ v ≠ 0) (fixed : ((ρ v)^2)^(p₀*p₀) = (ρ v)^2)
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
        ∃ f : PTm n, Γ ⊢[PRAAx] scalarCurveAction p (d+d) D D R S d a (actionScalar q D R S p) b f := by
  obtain ⟨b, hb, action⟩ := exists_signed_square_action ρ kernel first second comm prime₀ degree
    twoUnit nz good mixed square nonsquare ne fixed p hp modulus odd
  refine ⟨b, hb, ?_⟩
  intro d S a hd q j D u R hq hD hR ctx
  have hk := le_trans hd (le_add_right d d)
  have signed := inert_signed_action q p D S j b hp.andE₁ hq
    (ModularArithmetic.base_divides_power _ _ hp.andE₁ hk) (MonicBasis.inert_degree p hp.andE₁)
    (prime_power_inverse p (d+d) b hp hk hb)
  exact action (d+d) D R S d a hq hD hR hd hk (inert_square p hp)
    (packet_hom _ _ _ _ _ _ _ _ signed.andE₁)

#print axioms inert_model_action

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.LiftSubst.Theta
