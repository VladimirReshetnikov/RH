import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullCouplingThetaProjectHom
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullCouplingThetaInertSymmetryTwist
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullCouplingThetaInertActionTests
import IPRADerivations.Algebra.DividedPowers.InertSampleAction

/-! # Both inert calculations from the sample symmetry and a denominator

Compute the scalar before forming the weighted packet. The symmetry
over its translated extension supplies the action of p required by
both the twist and the logarithm. -/

set_option autoImplicit false
set_option maxHeartbeats 3600000
set_option maxRecDepth 15500

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.LiftSubst.Theta

open_ipra
open LeanProofs.IPRA.Algebra.FiniteSeries
open LeanProofs.IPRA.Algebra.PolynomialWords (noRoot noRoot_not_dvd)
open LeanProofs.IPRA.Algebra.DividedPowers
open LeanProofs.IPRA.Foundations.MasterCertificate (entry)
open Coefficients TableRing
open Cleared (translatedCurveTwist inertSampleScalar inert_sample_scalar_unit inert_sample_action)
open OrdinaryRing (scalarAction)
open Primes (prime)
open HeckeColengthResidueSums (scalarVector)
open ModularArithmetic (primePowerInverse)
open TerminalJetExponential (inertDegree)
open MonicCoefficients (translatedRelation translatedParameter translationEmbeddingData
  translation_split_linear translatedData evenRetraction)

variable {n : ℕ} {Γ : List (Fm PTm n)}

theorem inert_twist_of_sample (p d S a δ t g m P B e : PTm n)
    (hp : Γ ⊢[PRAAx] prime p) (hd : Γ ⊢[PRAAx] le one d)
    (odd : Γ ⊢[PRAAx] rem p two ≐ one)
    (miss : Γ ⊢[PRAAx] noRoot p δ) :
    let k := d+d
    let q := pw p k
    let D := inertDegree p
    let b := inertSampleScalar p D a
    let u := pred q * primePowerInverse p k b
    let R := weightedRoot q p u
    let J := two*D
    let r := translatedRelation q p D u δ
    let x := translationEmbeddingData q p D t u δ
    let α := monicRoot p k D t u δ
    let A := inst2 packedEvalBody a x
    let Y := translatedCoordinate p k J r t d A
    let hq := le_trans hp.andE₁ (le_base_pw (le_trans hd (le_add_right d d)))
    let maps := translation_split_linear q p D S u δ t hq (ExponentialScales.inert_degree p hp.andE₁)
    let split := maps.andE₁
    let ctx : TableContext Γ := ⟨q,J,r,t,d,hq,split.andE₁,split.andE₂.andE₁⟩
    (Γ ⊢[PRAAx] jetRescale q J r t (succ d) α Y ≐ evalJet q J r t d (succ d) Y g) →
    (Γ ⊢[PRAAx] entry P zero ≐ coeffUnit q J r t) →
    constantTable ctx (entry P one) = constantTable ctx (inst2 packedEvalBody B x) →
    curveThetaTest ctx A (coeffZero q J) α δ m P (constantTable ctx e) →
    let β := coeffScale q D (primePowerInverse p k δ) B
    let h := quadraticWeight q D p β
    let L := actionScalar q D R S
    let V := scalarVector q D (pred q) (L b)
    Γ ⊢[PRAAx] parameterPacket q p D D R S (L u) V ⋏ curveDilation p d D D R S V a ⋏
      translatedCurveTwist p k D S u δ t d a h ⋏
      inertLogResult p d R S V a h (inertSymmetryCoefficient p d S a u δ t g) := by
  intro k q D b u R J r x α A Y hq maps split ctx sym hP row test β h L V
  let X := translatedParameter q p D t u δ
  let y := translatedData q D R S δ
  let G := WordField.maximal p two (rem δ p)
  let l := rem G p
  let j := coef p G one
  let c := primePowerInverse p one (mixedNorm δ l j)
  let Z := mixedSpeed q J r t l j α
  have hk := le_trans hd (le_add_right d d)
  have unit := noRoot_not_dvd (le_trans Common.one_le_two hp.andE₁) miss
  have root := monic_root p k D t u δ hp hk
    (le_trans Common.one_le_two (ExponentialScales.inert_degree p hp.andE₁)) odd unit
  have seeds := quadratic_seeds hp hk split.andE₁ split.andE₂.andE₁ miss root.andE₁ root.andE₂
  ipra_rcases seeds as ⟨hl,hj,hc,inv,norm,gen⟩
  have cal := curve_theta_calibrated ctx packedEvalBody x D A α δ (primePowerInverse p k δ) m P B e
    hd (ModularArithmetic.prime_power_inverse p k δ hp hk unit)
    (monic_eval_scales q J r t X D (table_modulus_pos ctx)) hP row test
  have bal := packed_quadratic_balance ctx X D p δ α β hd (ModularArithmetic.odd_power p k odd) root.andE₂
  let E := quadraticShift q J δ (inst2 packedEvalBody β x)
  let w := quadraticCorrection q J δ (inst2 packedEvalBody β x)
  have act := inert_sample_action p d S a δ t g hp hd odd miss sym
  exact inert_action_tests packedEvalBody evenRetraction p d S a b J r t x y l j α c
    (inverseNormError p k J r t Z c) g (scalarAction q D R S d a p) h δ m P E w
    hp hd odd (inert_sample_scalar_unit p D a hp.andE₁) hc hl hj
    (.andI split (.andI maps.andE₂ (.andI norm (.andI gen (.andI sym act)))))
    root.andE₁ root.andE₂ unit inv hP (packed_eval_fixed ctx X D h).normalized
    bal.andE₁ bal.andE₂ cal

#print axioms inert_twist_of_sample

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.LiftSubst.Theta
