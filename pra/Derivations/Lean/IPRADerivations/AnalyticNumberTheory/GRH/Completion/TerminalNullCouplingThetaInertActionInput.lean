import IPRADerivations.Algebra.DividedPowers.TranslatedActionInput
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullCouplingThetaInertInput

/-! # The inert coefficient test from the action of p

Use the descended linear orbit for the coordinate change. The action
of p may be any polynomial with the specified motion and residue.
There is no derivative hypothesis at the square of the prime. -/

set_option autoImplicit false
set_option maxHeartbeats 2200000
set_option maxRecDepth 7400

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.LiftSubst.Theta

open_ipra
open LeanProofs.IPRA.Algebra.FiniteSeries
open LeanProofs.IPRA.Algebra
open Primes (prime)
open Coefficients
open ModularArithmetic (primePowerInverse prime_power_inverse)
open TerminalJetExponential (inertDegree inert_square)
open DividedPowers.OrdinaryRing
open DividedPowers.Cleared (scalarCurveAction translated_input_of_action)

variable {n : ℕ} {Γ : List (Fm PTm n)}

theorem inert_input_of_action (φ ψ : PTm 2) (p d S a b J r s x y l m α c W g f : PTm n)
    (hp : Γ ⊢[PRAAx] prime p) (hd : Γ ⊢[PRAAx] le one d)
    (hb : Γ ⊢[PRAAx] neg (rem b p ≐ zero))
    (hc : Γ ⊢[PRAAx] neg (dvd p c))
    (hl : Γ ⊢[PRAAx] le one l) (hm : Γ ⊢[PRAAx] le one m)
    (data :
      let q := pw p (d+d)
      let j := primePowerInverse p (d+d) b
      let D := inertDegree p
      let u := pred q * j
      let R := weightedRoot q p u
      let Z := linearSpeed q J r s l m α
      let z := coeffLift p (d+d) J r s Z
      let Y := translatedCoordinate p (d+d) J r s d (inst2 φ a x)
      Γ ⊢[PRAAx] splitCoeffMap φ ψ q D R S J r s x y ⋏ coeffLinear φ ψ q D R S J r s x y ⋏
        inverseNormResidue p (d+d) J r s Z c W ⋏ primitiveResidue p (d+d) J r s z (pred (pw p two)) ⋏
        jetRescale q J r s (succ d) α Y ≐ evalJet q J r s d (succ d) Y g ⋏
        scalarCurveAction p (d+d) D D R S d a (actionScalar q D R S p) b f) :
    let q := pw p (d+d)
    let j := primePowerInverse p (d+d) b
    let D := inertDegree p
    let u := pred q * j
    let R := weightedRoot q p u
    Γ ⊢[PRAAx] curveInputTest p d D D R S a (actionScalar q D R S b) := by
  intro q j D u R
  have hk := le_trans hd (le_add_right d d)
  have hq := le_trans hp.andE₁ (le_base_pw hk)
  have hD := le_trans Common.one_le_two (MonicBasis.inert_degree p hp.andE₁)
  have hR := weighted_root_lt q p D u (le_trans Common.one_le_two hq) hD
  ipra_rcases data as ⟨split,lin,norm,gen,sym,act⟩
  have change := inert_coordinate_change φ ψ p (d+d) D D R S d a J r s x y l m α c W g
    hp hk hD hR hd (inert_square p hp) hc hl hm
    (.andI split (.andI lin (.andI norm (.andI gen sym))))
  have signed := inert_signed_action q p D S j b hp.andE₁ hq
    (ModularArithmetic.base_divides_power _ _ hp.andE₁ hk) (MonicBasis.inert_degree p hp.andE₁)
    (prime_power_inverse p (d+d) b hp hk hb)
  let E := inertCoordinate φ ψ p (d+d) D D d a J r s x y l m α g
  have room : Γ ⊢[PRAAx] lt d (d+d) :=
    le_congr (by ipra_ring) (.eqRefl _) (Common.add_le_add (le_refl d) hd)
  exact translated_input_of_action p (d+d) D R S d a b E f hp hq (MonicBasis.inert_degree p hp.andE₁)
    hR hd room (ModularArithmetic.base_divides_power _ _ hp.andE₁ hk)
    (packet_hom _ _ _ _ _ _ _ _ signed.andE₁) (.andI change.andE₁ (.andI change.andE₂ act))

#print axioms inert_input_of_action

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.LiftSubst.Theta
