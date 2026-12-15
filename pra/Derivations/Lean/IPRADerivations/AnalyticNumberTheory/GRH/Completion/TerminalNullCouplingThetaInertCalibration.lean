import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullCouplingThetaInertOddMap
import IPRADerivations.Algebra.DividedPowers.OddMapCalibration

/-! # Compute the local inert weight from the denominator slope

When row one comes from the base, the known inverse of δ gives
a base coefficient for β and hence a specific local weight. The
comparison with a prescribed global source remains separate. -/

set_option autoImplicit false
set_option maxHeartbeats 1150000
set_option maxRecDepth 7400

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.LiftSubst.Theta

open_ipra
open LeanProofs.IPRA.PTm (num)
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

theorem inert_calibrated_tests (r₀ m₀ t₀ : ℕ) (p d S a b s A B C b₁ δ P : PTm n)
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
    let β := coeffScale q D (primePowerInverse p k δ) b₁
    let h := quadraticWeight q D p β
    ∀ (W Q T : Polynomial (Carrier ctx)),
    RationalMap.OddMapData (constantTable ctx (inst2 φ a x)) (constantTable ctx α) W Q T r₀ →
    PolynomialRows ctx A (m₀+1) W → PolynomialRows ctx B (m₀+1) (Q ^ 2) →
    PolynomialRows ctx C (m₀+1) (Q * T) → PolynomialRows ctx P (t₀+2) Q →
    tableScalar ctx δ = 2 * (r₀ : Carrier ctx) + 1 →
    (Γ ⊢[PRAAx] entry P one ≐ inst2 φ b₁ x) →
    (Γ ⊢[PRAAx] le (p*p) d ⟶ primeSquareResidue p k D (inertDerivative p k D R S a)
      (actionScalar q D R S b)) →
    (Γ ⊢[PRAAx] entry A zero ≐ coeffZero q J) →
    (Γ ⊢[PRAAx] entry B zero ≐ coeffUnit q J r s) →
    (Γ ⊢[PRAAx] entry P zero ≐ coeffUnit q J r s) →
    let L := actionScalar q D R S
    let V := scalarVector q D (pred q) (L b)
    let X := MonicBasis.basis q D one
    let G := WordField.maximal p two (rem δ p)
    let l := rem G p
    let m := coef p G one
    let c := primePowerInverse p one (mixedNorm δ l m)
    let Z := linearSpeed q J r s l m α
    let z := coeffLift p k J r s Z
    let g := polynomialMapAction q J r s d (inst2 φ a x) (num m₀) A B C
    let E := inertCoordinate φ ψ p k D D d a J r s x y l m α g
    Γ ⊢[PRAAx] parameterPacket q p D D R S (L u) V ⋏ curveDilation p d D D R S V a ⋏
      integralTwist p k J r s d two z c
        (jetMap φ (succ d) x (curveSeries p k D R S X d a h)) ⋏
      inertLogResult p d R S V a h (inertLogCoefficient p d R S (L u) a E) := by
  intro k q D u R J r x y α hq maps split ctx φ ψ β h W Q T map ra rb rc rp exponent linear
    deriv hA hB hP
  have hk := le_trans hd (le_add_right d d)
  have unit := noRoot_not_dvd (le_trans Common.one_le_two hp.andE₁) miss
  have inv := ModularArithmetic.prime_power_inverse p k δ hp hk unit
  have scale := monic_eval_scales q J r s (translatedParameter q p D s u δ) D
    (table_modulus_pos ctx)
  have cal := mapped_slope_calibration (c := ctx) (T := P) (Q := Q) (t := t₀)
    φ x D δ (primePowerInverse p k δ) b₁ inv scale rp linear
  exact inert_odd_map_tests r₀ m₀ t₀ p d S a b s A B C β δ P hp hd odd hb miss
    W Q T map ra rb rc rp exponent cal deriv hA hB hP

#print axioms inert_calibrated_tests

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.LiftSubst.Theta
