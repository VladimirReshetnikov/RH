import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullCouplingThetaInertSample
import IPRADerivations.Algebra.DividedPowers.HorizontalThetaAction

/-! # Computing the inert twist and logarithm from a horizontal identity

The same denominator at two extra rows supplies the symmetry
series in the translated ring and calibrates the base weight.
The scalar is read from the reduction of the base curve. -/

set_option autoImplicit false
set_option maxHeartbeats 3600000
set_option maxRecDepth 15500

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.LiftSubst.Theta

open_ipra
open LeanProofs.IPRA.Algebra.FiniteSeries
open LeanProofs.IPRA.Algebra.PolynomialWords (noRoot noRoot_not_dvd weighted_root_lt)
open LeanProofs.IPRA.Algebra.DividedPowers
open LeanProofs.IPRA.Foundations.MasterCertificate (entry)
open Coefficients TableRing
open Cleared (translatedCurveTwist mappedThetaAction horizontal_action_map)
open Primes (prime)
open HeckeColengthResidueSums (scalarVector)
open ModularArithmetic (primePowerInverse)
open TerminalJetExponential (inertDegree)
open MonicCoefficients (translatedRelation translationEmbeddingData translation_split_linear)

variable {n : ℕ} {Γ : List (Fm PTm n)}

theorem inert_twist_of_denominator (p d S a δ t m P e : PTm n)
    (hp : Γ ⊢[PRAAx] prime p) (hd : Γ ⊢[PRAAx] le one d)
    (odd : Γ ⊢[PRAAx] rem p two ≐ one)
    (miss : Γ ⊢[PRAAx] noRoot p δ) :
    let k := d+d
    let q := pw p k
    let D := inertDegree p
    let b := Cleared.inertSampleScalar p D a
    let u := pred q * primePowerInverse p k b
    let R := weightedRoot q p u
    let J := two*D
    let r := translatedRelation q p D u δ
    let x := translationEmbeddingData q p D t u δ
    let α := monicRoot p k D t u δ
    let j := primePowerInverse p k δ
    let g := mappedThetaAction packedEvalBody q J r t x d a α δ j m P e
    (Γ ⊢[PRAAx] entry P zero ≐ coeffUnit q D R S) →
    (Γ ⊢[PRAAx] horizontalThetaFormula q D R S (succ (succ d)) a
      (coeffScalar q D R S (pred q * δ)) δ m P e) →
    let β := coeffScale q D (primePowerInverse p k δ) (entry P one)
    let h := quadraticWeight q D p β
    let L := actionScalar q D R S
    let V := scalarVector q D (pred q) (L b)
    Γ ⊢[PRAAx] parameterPacket q p D D R S (L u) V ⋏ curveDilation p d D D R S V a ⋏
      translatedCurveTwist p k D S u δ t d a h ⋏
      inertLogResult p d R S V a h (inertSymmetryCoefficient p d S a u δ t g) := by
  intro k q D b u R J r x α j g hP formula β h L V
  have hk := le_trans hd (le_add_right d d)
  have hq := le_trans hp.andE₁ (le_base_pw hk)
  have dim := ExponentialScales.inert_degree p hp.andE₁
  have hD := le_trans Common.one_le_two dim
  have hR := weighted_root_lt q p D u (le_trans Common.one_le_two hq) hD
  have split := (translation_split_linear q p D S u δ t hq dim).andE₁
  have unit := noRoot_not_dvd (le_trans Common.one_le_two hp.andE₁) miss
  have root := monic_root p k D t u δ hp hk hD odd unit
  obtain ⟨sym,initial,linear,test⟩ := horizontal_action_map packedEvalBody p k D R S J r t x
    d a α δ j m P e hp odd hd hq hD hR split.andE₁ split.andE₂.andE₁ split.andE₂.andE₂.andE₁
    root.andE₂ (ModularArithmetic.prime_power_inverse p k δ hp hk unit) hP formula
  exact inert_twist_of_sample p d S a δ t g m _ (entry P one) (inst2 packedEvalBody e x)
    hp hd odd miss sym initial linear test

#print axioms inert_twist_of_denominator

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.LiftSubst.Theta
