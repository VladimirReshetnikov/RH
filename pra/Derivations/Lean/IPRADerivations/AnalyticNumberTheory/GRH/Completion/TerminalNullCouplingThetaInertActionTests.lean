import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullCouplingThetaInertActionInput
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullCouplingThetaInertDerivativeLog
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullCouplingThetaInertMixedTwist

/-! # The inert tests from the two actions

The extension symmetry supplies the orbit and the mapped twist.
The scalar action on the base supplies the exceptional row for
both the dilation and the logarithm. Both actions may be obtained
by any construction giving the indicated finite identities. -/

set_option autoImplicit false
set_option maxHeartbeats 3500000
set_option maxRecDepth 7400

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.LiftSubst.Theta

open_ipra
open LeanProofs.IPRA.Algebra.FiniteSeries
open LeanProofs.IPRA.Algebra
open DividedPowers.Cleared (scalarCurveAction)
open Primes (prime)
open Fermat (subst_prime)
open Coefficients
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry sequence subst_sequence sequence_decode)
open LeanProofs.IPRA.Algebra.DividedPowers
open LeanProofs.IPRA.Foundations.SequenceComposition (entry_congr sequence_congr_bounded sequence_eq_of_entries)
open DividedPowers.TableRing DividedPowers.OrdinaryRing
open HeckeColengthResidueSums (scalarVector)
open ModularArithmetic (primePowerInverse)
open TerminalJetExponential (inertDegree inert_square)

variable {n : ℕ} {Γ : List (Fm PTm n)}

theorem inert_action_tests (φ ψ : PTm 2) (p d S a b J r s x y l m α c W g f h δ t P e w : PTm n)
    (hp : Γ ⊢[PRAAx] prime p) (hd : Γ ⊢[PRAAx] le one d)
    (odd : Γ ⊢[PRAAx] rem p two ≐ one)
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
        scalarCurveAction p (d+d) D D R S d a (actionScalar q D R S p) b f)
    (hα : let q := pw p (d+d)
      Γ ⊢[PRAAx] coeffMul q J r s (coeffUnit q J r s) α ≐ α)
    (sqα : let q := pw p (d+d)
      Γ ⊢[PRAAx] coeffMul q J r s α α ≐ coeffScale q J (pred q) (coeffScalar q J r s δ))
    (hδ : Γ ⊢[PRAAx] neg (dvd p δ))
    (inv : Γ ⊢[PRAAx] rem (c * mixedNorm δ l m) p ≐ one)
    (hP : Γ ⊢[PRAAx] entry P zero ≐ coeffUnit (pw p (d+d)) J r s)
    (norm : Γ ⊢[PRAAx] coeffScale (pw p (d+d)) J one (inst2 φ h x) ≐ inst2 φ h x)
    (he : let q := pw p (d+d)
      Γ ⊢[PRAAx] coeffScale q J (pred q) e ≐ coeffScale q J two w)
    (balance : let q := pw p (d+d)
      let H := inst2 φ h x
      Γ ⊢[PRAAx] coeffAdd q J (coeffScale q J p w)
        (coeffMul q J r s (coeffPower q J r s α two) H) ≐ coeffScale q J δ H)
    (test :
      let q := pw p (d+d)
      let hq := le_trans hp.andE₁ (le_base_pw (le_trans hd (le_add_right d d)))
      let split := data.andE₁
      let ctx : TableContext Γ := ⟨q, J, r, s, d, hq, split.andE₁, split.andE₂.andE₁⟩
      curveThetaTest ctx (inst2 φ a x) (coeffZero q J) α δ t P (ofTable ctx (jetConst q J d e))) :
    let q := pw p (d+d)
    let j := primePowerInverse p (d+d) b
    let D := inertDegree p
    let u := pred q * j
    let R := weightedRoot q p u
    let L := actionScalar q D R S
    let V := scalarVector q D (pred q) (L b)
    let X := MonicBasis.basis q D one
    let Z := linearSpeed q J r s l m α
    let z := coeffLift p (d+d) J r s Z
    let E := inertCoordinate φ ψ p (d+d) D D d a J r s x y l m α g
    Γ ⊢[PRAAx] parameterPacket q p D D R S (L u) V ⋏ curveDilation p d D D R S V a ⋏
      integralTwist p (d+d) J r s d two z c
        (jetMap φ (succ d) x (curveSeries p (d+d) D R S X d a h)) ⋏
      inertLogResult p d R S V a h (inertLogCoefficient p d R S (L u) a E) := by
  have check := inert_input_of_action φ ψ p d S a b J r s x y l m α c W g f hp hd hb hc hl hm data
  ipra_rcases data as ⟨split,lin,residue,gen,sym,_⟩
  have input := Prf.andI split (.andI lin (.andI residue (.andI gen (.andI sym check))))
  have log := inert_input_log φ ψ p d S a b J r s x y l m α c W g h hp hd odd hb hc hl hm input
  have twist := inert_input_twist φ ψ p d S a b J r s x y l m α c W g h δ t P e w hp hd hb hc hl hm
    input hα sqα odd hδ inv hP norm he balance test
  exact .andI log.andE₁ (.andI log.andE₂.andE₁ (.andI twist.andE₂.andE₂ log.andE₂.andE₂))

#print axioms inert_action_tests

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.LiftSubst.Theta
