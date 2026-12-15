import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullCouplingThetaInertModelTests
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullCouplingThetaInertWeight

/-! # The inert tests over the constructed quadratic extension

Choose the generator and its inverse norm in the residue field.
The common slope determines the base correction and the shift in
the extension. No action tables, derivative residue or separate
theta test are required. -/

set_option autoImplicit false
set_option maxHeartbeats 3500000
set_option maxRecDepth 7400

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.LiftSubst.Theta

open_ipra
open LeanProofs.IPRA.Algebra.FiniteSeries
open LeanProofs.IPRA.Algebra
open Primes (prime)
open LeanProofs.IPRA.Algebra.PolynomialWords (noRoot noRoot_not_dvd)
open Coefficients
open LeanProofs.IPRA.Foundations.MasterCertificate (entry)
open LeanProofs.IPRA.Algebra.DividedPowers
open DividedPowers.TableRing DividedPowers.OrdinaryRing
open HeckeColengthResidueSums (scalarVector)
open DividedPowers.Cleared (scalarCurveAction)
open DividedPowers.RationalMap (OddIdentities)
open ModularArithmetic (primePowerInverse)
open TerminalJetExponential (inertDegree)

open MonicCoefficients (translation_split_linear translationEmbeddingData translatedData
  translatedRelation translatedParameter)

variable {n : ℕ} {Γ : List (Fm PTm n)}

theorem inert_model_weight {L₀ : Type*} [CommRing L₀] {v z₀ : L₀}
    {V₀ P₀ W₀ : Polynomial L₀} {r₀ : ℕ}
    (ids : OddIdentities v z₀ V₀ P₀ W₀ r₀) (hv : V₀.coeff 0 = 0) (hp0 : P₀.coeff 0 = 1)
    (p d S a b s β δ : PTm n)
    (hp : Γ ⊢[PRAAx] prime p) (hd : Γ ⊢[PRAAx] le one d)
    (odd : Γ ⊢[PRAAx] rem p two ≐ one)
    (hb : Γ ⊢[PRAAx] neg (rem b p ≐ zero))
    (miss : Γ ⊢[PRAAx] noRoot p δ) :
    let k := d+d
    let q := pw p k
    let D := inertDegree p
    let u := pred q * primePowerInverse p k b
    let R := weightedRoot q p u
    let J := two*D
    let r := translatedRelation q p D u δ
    let x := translationEmbeddingData q p D s u δ
    let y := translatedData q D R S δ
    let α := monicRoot p k D s u δ
    let hq := le_trans hp.andE₁ (le_base_pw (le_trans hd (le_add_right d d)))
    let maps := translation_split_linear q p D S u δ s hq (ExponentialScales.inert_degree p hp.andE₁)
    let split := maps.andE₁
    let ctx : TableContext Γ := ⟨q,J,r,s,d,hq,split.andE₁,split.andE₂.andE₁⟩
    let φ := packedEvalBody
    let ψ := MonicCoefficients.evenRetraction
    let h := quadraticWeight q D p β
    (∃ f : PTm n, Γ ⊢[PRAAx] scalarCurveAction p k D D R S d a (actionScalar q D R S p) b f) →
    ∀ χ : L₀ →+* Carrier ctx, χ v = constantTable ctx (inst2 φ a x) → χ z₀ = constantTable ctx α →
    tableScalar ctx δ = 2 * (r₀ : Carrier ctx) + 1 →
    χ (P₀.coeff 1) = tableScalar ctx δ * constantTable ctx (inst2 φ β x) →
    let L := actionScalar q D R S
    let V := scalarVector q D (pred q) (L b)
    let X := MonicBasis.basis q D one
    let G := WordField.maximal p two (rem δ p)
    let l := rem G p
    let m := coef p G one
    let c := primePowerInverse p one (mixedNorm δ l m)
    let Z := linearSpeed q J r s l m α
    let z := coeffLift p k J r s Z
    ∃ g : PTm n,
    let E := inertCoordinate φ ψ p k D D d a J r s x y l m α g
    Γ ⊢[PRAAx] parameterPacket q p D D R S (L u) V ⋏ curveDilation p d D D R S V a ⋏
      integralTwist p k J r s d two z c
        (jetMap φ (succ d) x (curveSeries p k D R S X d a h)) ⋏
      inertLogResult p d R S V a h (inertLogCoefficient p d R S (L u) a E) := by
  intro k q D u R J r x y α hq maps split ctx φ ψ h scalar χ base speed degree slope
  have hk := le_trans hd (le_add_right d d)
  have hD := le_trans Common.one_le_two (ExponentialScales.inert_degree p hp.andE₁)
  have unit := noRoot_not_dvd (le_trans Common.one_le_two hp.andE₁) miss
  have root := monic_root p k D s u δ hp hk hD odd unit
  have bal := packed_quadratic_balance ctx (translatedParameter q p D s u δ) D p δ α β
    hd (ModularArithmetic.odd_power p k odd) root.andE₂
  let e := quadraticShift q J δ (inst2 φ β x)
  let w := quadraticCorrection q J δ (inst2 φ β x)
  have norm := (packed_eval_fixed ctx (translatedParameter q p D s u δ) D h).normalized
  have seeds := quadratic_seeds hp hk split.andE₁ split.andE₂.andE₁ miss root.andE₁ root.andE₂
  let G := WordField.maximal p two (rem δ p)
  let l := rem G p
  let m := coef p G one
  let c := primePowerInverse p one (mixedNorm δ l m)
  let Z := linearSpeed q J r s l m α
  have shift : constantTable ctx e = 2 * χ (P₀.coeff 1) := by
    unfold e quadraticShift
    rw [constant_table_two, constant_table_scale, slope]
  have hl := seeds.andE₁
  have hm := seeds.andE₂.andE₁
  have rest := seeds.andE₂.andE₂
  exact inert_model_tests ids hv hp0 φ ψ p d S a b J r s x y l m α c (inverseNormError p k J r s Z c)
    h δ e w hp hd odd hb rest.andE₁ hl hm
    (.andI split (.andI maps.andE₂ rest.andE₂.andE₂)) scalar root.andE₁ root.andE₂ unit
    rest.andE₂.andE₁ norm bal.andE₁ bal.andE₂ χ base speed degree shift

#print axioms inert_model_weight

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.LiftSubst.Theta
