import IPRADerivations.Algebra.DividedPowers.OddActionExistence
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullCouplingThetaInertActionTests
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullCouplingThetaInertModelAction

/-! # The three local tests with no coded action or denominator tables

The scalar action is the conclusion of `inert_model_action` for a
realization over the base. The second realization is over the extension.
Its degree and the slope of its denominator determine the theta test.
The only coordinate in the conclusion is obtained from the symmetry. -/

set_option autoImplicit false
set_option maxHeartbeats 3500000
set_option maxRecDepth 7400

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.LiftSubst.Theta

open_ipra
open LeanProofs.IPRA.Algebra.FiniteSeries
open LeanProofs.IPRA.Algebra
open DividedPowers.Cleared (scalarCurveAction exists_translated_odd_tests)
open DividedPowers.RationalMap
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

theorem inert_model_tests {L : Type*} [CommRing L] {v z₀ : L} {V₀ P₀ W₀ : Polynomial L} {r₀ : ℕ}
    (ids : OddIdentities v z₀ V₀ P₀ W₀ r₀) (hv : V₀.coeff 0 = 0) (hp0 : P₀.coeff 0 = 1)
    (φ ψ : PTm 2) (p d S a b J r s x y l m α c W h δ e w : PTm n)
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
      Γ ⊢[PRAAx] splitCoeffMap φ ψ q D R S J r s x y ⋏ coeffLinear φ ψ q D R S J r s x y ⋏
        inverseNormResidue p (d+d) J r s Z c W ⋏ primitiveResidue p (d+d) J r s z (pred (pw p two)))
    (scalar :
      let q := pw p (d+d)
      let j := primePowerInverse p (d+d) b
      let D := inertDegree p
      let u := pred q * j
      let R := weightedRoot q p u
      ∃ f : PTm n, Γ ⊢[PRAAx] scalarCurveAction p (d+d) D D R S d a (actionScalar q D R S p) b f)
    (hα : let q := pw p (d+d)
      Γ ⊢[PRAAx] coeffMul q J r s (coeffUnit q J r s) α ≐ α)
    (sqα : let q := pw p (d+d)
      Γ ⊢[PRAAx] coeffMul q J r s α α ≐ coeffScale q J (pred q) (coeffScalar q J r s δ))
    (hδ : Γ ⊢[PRAAx] neg (dvd p δ))
    (inv : Γ ⊢[PRAAx] rem (c * mixedNorm δ l m) p ≐ one)
    (norm : Γ ⊢[PRAAx] coeffScale (pw p (d+d)) J one (inst2 φ h x) ≐ inst2 φ h x)
    (he : let q := pw p (d+d)
      Γ ⊢[PRAAx] coeffScale q J (pred q) e ≐ coeffScale q J two w)
    (balance : let q := pw p (d+d)
      let H := inst2 φ h x
      Γ ⊢[PRAAx] coeffAdd q J (coeffScale q J p w)
        (coeffMul q J r s (coeffPower q J r s α two) H) ≐ coeffScale q J δ H) :
    let q := pw p (d+d)
    let hq := le_trans hp.andE₁ (le_base_pw (le_trans hd (le_add_right d d)))
    let split := data.andE₁
    let ctx : TableContext Γ := ⟨q,J,r,s,d,hq,split.andE₁,split.andE₂.andE₁⟩
    ∀ χ : L →+* Carrier ctx, χ v = constantTable ctx (inst2 φ a x) → χ z₀ = constantTable ctx α →
      tableScalar ctx δ = 2 * (r₀ : Carrier ctx) + 1 →
      constantTable ctx e = 2 * χ (P₀.coeff 1) →
      ∃ g : PTm n,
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
  intro q hq split ctx χ base speed degree slope
  obtain ⟨f, mul⟩ := scalar
  obtain ⟨g, t, T, motion, unit, theta⟩ := exists_translated_odd_tests ids hv hp0 p (d+d) J r s d
    (inst2 φ a x) α δ e hp hq split.andE₁ split.andE₂.andE₁ hd odd χ base speed degree slope
  refine ⟨g, ?_⟩
  ipra_rcases data as ⟨map,lin,residue,gen⟩
  exact inert_action_tests φ ψ p d S a b J r s x y l m α c W g f h δ t T e w hp hd odd hb hc hl hm
    (.andI map (.andI lin (.andI residue (.andI gen (.andI motion mul)))))
    hα sqα hδ inv unit norm he balance theta

#print axioms inert_model_tests

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.LiftSubst.Theta
