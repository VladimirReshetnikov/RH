import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullCouplingThetaInertGenerator
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullCouplingBinomialRoot
import IPRADerivations.Algebra.DividedPowers.MonicRoot
import IPRADerivations.Algebra.FiniteSeries.TranslatedEmbedding

/-! # A computed quadratic extension for the inert tests

For X^D = pu use Y² + δ = X. The even projection descends the
coordinate, while the corrected Y supplies the square root of −δ.
The remaining inputs concern the curve, its action and the derivative. -/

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
open ModularArithmetic (primePowerInverse)
open TerminalJetExponential (inertDegree)

open MonicCoefficients (translation_split_linear translationEmbeddingData translatedData
  translatedRelation translatedParameter)

variable {n : ℕ} {Γ : List (Fm PTm n)}

theorem inert_extension_tests (p d S a b s u₀ A B C h δ t P e w : PTm n)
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
    let H := inst2 φ h x
    (Γ ⊢[PRAAx] le (p*p) d ⟶ primeSquareResidue p k D (inertDerivative p k D R S a)
      (actionScalar q D R S b)) →
    (Γ ⊢[PRAAx] entry A zero ≐ coeffZero q J) →
    (Γ ⊢[PRAAx] entry B zero ≐ coeffUnit q J r s) →
    curvePolynomialCertificate ctx (inst2 φ a x) (coeffZero q J) α u₀ A B C →
    (Γ ⊢[PRAAx] entry P zero ≐ coeffUnit q J r s) →
    (Γ ⊢[PRAAx] coeffScale q J (pred q) e ≐ coeffScale q J two w) →
    (Γ ⊢[PRAAx] coeffAdd q J (coeffScale q J p w)
      (coeffMul q J r s (coeffPower q J r s α two) H) ≐ coeffScale q J δ H) →
    curveThetaTest ctx (inst2 φ a x) (coeffZero q J) α δ t P (ofTable ctx (jetConst q J d e)) →
    let L := actionScalar q D R S
    let V := scalarVector q D (pred q) (L b)
    let X := MonicBasis.basis q D one
    let G := WordField.maximal p two (rem δ p)
    let l := rem G p
    let m := coef p G one
    let c := primePowerInverse p one (mixedNorm δ l m)
    let Z := linearSpeed q J r s l m α
    let z := coeffLift p k J r s Z
    let g := polynomialMapAction q J r s d (inst2 φ a x) u₀ A B C
    let E := inertCoordinate φ ψ p k D D d a J r s x y l m α g
    Γ ⊢[PRAAx] parameterPacket q p D D R S (L u) V ⋏ curveDilation p d D D R S V a ⋏
      integralTwist p k J r s d two z c
        (jetMap φ (succ d) x (curveSeries p k D R S X d a h)) ⋏
      inertLogResult p d R S V a h (inertLogCoefficient p d R S (L u) a E) := by
  intro k q D u R J r x y α hq maps split ctx φ ψ H deriv hA hB cert hP he balance test
  have hk := le_trans hd (le_add_right d d)
  have hD := le_trans Common.one_le_two (ExponentialScales.inert_degree p hp.andE₁)
  have unit := noRoot_not_dvd (le_trans Common.one_le_two hp.andE₁) miss
  have root := monic_root p k D s u δ hp hk hD odd unit
  have eval := monic_eval_at (Γ := Γ) q J r s (translatedParameter q p D s u δ) D h
  have norm : Γ ⊢[PRAAx] coeffScale q J one H ≐ H :=
    (scalar_right_congr q J one eval).eqTrans
      ((monic_eval_reduced _ _ _ _ _ _ _ (le_trans Common.one_le_two hq)).eqTrans eval.eqSymm)
  exact inert_generator_tests φ ψ p d S a b J r s x y α u₀ A B C h δ t P e w hp hd odd hb miss
    (.andI split (.andI maps.andE₂ deriv)) hA hB cert root.andE₁ root.andE₂ hP norm he balance test

#print axioms inert_extension_tests

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.LiftSubst.Theta
