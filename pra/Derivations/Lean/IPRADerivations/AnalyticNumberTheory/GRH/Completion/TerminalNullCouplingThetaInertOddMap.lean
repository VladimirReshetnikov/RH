import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullCouplingThetaInertWeight
import IPRADerivations.Algebra.DividedPowers.OddMapQuadratic

/-! # The inert criterion from normalized odd map data

The degree bounds are external. The precision, prime and base
coefficients are terms. The comparison with β uses only the
linear coefficient of the denominator root. -/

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

theorem inert_odd_map_tests (r₀ m₀ t₀ : ℕ) (p d S a b s A B C β δ P : PTm n)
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
    let M := inst2 φ β x
    ∀ (W Q T : Polynomial (Carrier ctx)),
    RationalMap.OddMapData (constantTable ctx (inst2 φ a x)) (constantTable ctx α) W Q T r₀ →
    PolynomialRows ctx A (m₀+1) W → PolynomialRows ctx B (m₀+1) (Q ^ 2) →
    PolynomialRows ctx C (m₀+1) (Q * T) → PolynomialRows ctx P (t₀+2) Q →
    tableScalar ctx δ = 2 * (r₀ : Carrier ctx) + 1 →
    Q.coeff 1 = tableScalar ctx δ * constantTable ctx M →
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
  intro k q D u R J r x y α hq maps split ctx φ ψ h M W Q T map ra rb rc rp exponent linear
    deriv hA hB hP
  have hk := le_trans hd (le_add_right d d)
  have hD := le_trans Common.one_le_two (ExponentialScales.inert_degree p hp.andE₁)
  have unit := noRoot_not_dvd (le_trans Common.one_le_two hp.andE₁) miss
  have root := monic_root p k D s u δ hp hk hD odd unit
  have inv := ModularArithmetic.prime_power_inverse p k δ hp hk unit
  obtain ⟨cert,test⟩ := odd_map_quadratic_tests (c := ctx) (a := inst2 φ a x) (α := α)
    (A := A) (B := B) (C := C) (T := P) (m := m₀) (t := t₀) (d := r₀)
    (V := W) (P := Q) (D := T) δ (primePowerInverse p k δ) M
    (ModularArithmetic.odd_power p k odd) inv root.andE₂ map ra rb rc rp hA hB exponent linear
  exact inert_weight_tests p d S a b s (num m₀) A B C β δ (num t₀) P hp hd odd hb miss
    deriv hA hB cert hP test

#print axioms inert_odd_map_tests

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.LiftSubst.Theta
