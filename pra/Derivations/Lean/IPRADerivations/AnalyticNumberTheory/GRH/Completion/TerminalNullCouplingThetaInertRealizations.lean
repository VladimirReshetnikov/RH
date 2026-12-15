import IPRADerivations.Algebra.PolynomialWords.QuadraticNumeral
import IPRADerivations.Algebra.DividedPowers.MappedSlope
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullCouplingThetaInertModelWeight

/-! # The inert criterion with a base preimage of the slope

Select one sign for all precisions. The base ring and the quadratic
extension are then determined by the precision and the two packet
parameters. The ring maps need only realize the curve parameters,
the symmetry speed and a base preimage of the denominator slope. -/

set_option autoImplicit false
set_option maxHeartbeats 3500000
set_option maxRecDepth 7400

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.LiftSubst.Theta

open_ipra
open LeanProofs.IPRA.Algebra.FiniteSeries
open LeanProofs.IPRA.Algebra
open LeanProofs.IPRA.Foundations.NumeralPrimes (num_prime num_remainder)
open Primes (prime)
open LeanProofs.IPRA.Algebra.PolynomialWords (noRoot noRoot_not_dvd)
open Coefficients
open LeanProofs.IPRA.Foundations.MasterCertificate (entry)
open LeanProofs.IPRA.Algebra.DividedPowers
open DividedPowers.TableRing DividedPowers.OrdinaryRing
open HeckeColengthResidueSums (scalarVector)
open DividedPowers.Cleared (scalarCurveAction)
open DividedPowers.RationalMap
open LeanProofs.IPRA.PTm (num)
open ModularArithmetic (primePowerInverse)
open TerminalJetExponential (inertDegree)

open MonicCoefficients (translation_split_linear translationEmbeddingData translatedData
  translatedRelation translatedParameter)

variable {n : ℕ} {Γ : List (Fm PTm n)}

theorem inert_realizations {L K : Type*} [CommRing L] [IsDomain L]
    [IsIntegrallyClosed L] [CommRing K] [IsDomain K] {p₀ r e δ₀ : ℕ} [CharP K p₀]
    {v y : L} {V P U Q : Polynomial L} {α : K}
    (ρ : L →+* K) (kernel : ∀ x, ρ x = 0 → (p₀ : L) ∣ x)
    (first : OddCoordinate v (p₀ : L) V P r) (second : OddCoordinate v y U Q e)
    (comm : CommuteCoordinates V P U Q r e)
    (prime₀ : p₀.Prime) (degree : 2*r+1 = p₀*p₀)
    (twoUnit : IsUnit (2 : L)) (nz : (p₀ : L) ≠ 0)
    (good : IsUnit ((ρ v)^4 - 64)) (mixed : ρ y = 2 + α)
    (square : α^2 = -(δ₀ : K)) (nonsquare : ¬ IsSquare (-(δ₀ : ZMod p₀)))
    (ne : ρ v ≠ 0) (fixed : ((ρ v)^2)^(p₀*p₀) = (ρ v)^2)
    {L₀ : Type*} [CommRing L₀] {v₀ z₀ : L₀}
    {V₀ P₀ W₀ : Polynomial L₀} {r₀ : ℕ}
    (ids : OddIdentities v₀ z₀ V₀ P₀ W₀ r₀) (hv : V₀.coeff 0 = 0) (hp0 : P₀.coeff 0 = 1)
    (deg : δ₀ = 2*r₀+1) :
    let p := (num p₀ : PTm n)
    let hp := num_prime (Γ := Γ) prime₀
    ∃ b : PTm n, (Γ ⊢[PRAAx] neg (rem b p ≐ zero)) ∧
    ∀ (d S a s b₁ : PTm n) (hd : Γ ⊢[PRAAx] le one d),
    let δ := num δ₀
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
    let hD := le_trans Common.one_le_two (MonicBasis.inert_degree p hp.andE₁)
    let hR := weighted_root_lt q p D u (le_trans Common.one_le_two hq) hD
    let baseCtx : TableContext Γ := ⟨q,D,R,S,d,hq,hD,hR⟩
    ∀ τ : L →+* Carrier baseCtx, τ v = constantTable baseCtx a →
    ∀ χ : L₀ →+* Carrier ctx, χ v₀ = constantTable ctx (inst2 φ a x) → χ z₀ = constantTable ctx α →
    χ (P₀.coeff 1) = constantTable ctx (inst2 φ b₁ x) →
    let β := coeffScale q D (primePowerInverse p k δ) b₁
    let h := quadraticWeight q D p β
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
  intro p hp
  have parity : p₀ % 2 = 1 := by
    have eq : p₀*p₀ % 2 = 1 := by rw [← degree]; omega
    rw [Nat.mul_mod] at eq
    rcases Nat.mod_two_eq_zero_or_one p₀ with zero | one
    · simp [zero] at eq
    · exact one
  have odd : Γ ⊢[PRAAx] rem p two ≐ one := by
    have h := num_remainder (Γ := Γ) p₀ 2 (by decide)
    rw [parity] at h
    exact h
  have miss := PolynomialWords.noRoot_numeral (Γ := Γ) prime₀.pos nonsquare
  obtain ⟨b, hb, action⟩ := inert_model_action ρ kernel first second comm prime₀ degree twoUnit nz
    good mixed square nonsquare ne fixed p hp (.eqRefl _) odd
  refine ⟨b, hb, ?_⟩
  intro d S a s b₁ hd δ k q D u R J r x y α hq maps split ctx φ ψ hD hR baseCtx τ base χ param speed slope
  have hk := le_trans hd (le_add_right d d)
  have unit := noRoot_not_dvd (le_trans Common.one_le_two hp.andE₁) miss
  have inv := ModularArithmetic.prime_power_inverse p k δ hp hk unit
  have scale := monic_eval_scales q J r s (translatedParameter q p D s u δ) D (table_modulus_pos ctx)
  have cal := normalize_mapped_slope (c := ctx) φ x D δ (primePowerInverse p k δ) b₁ inv scale slope
  have exponent : tableScalar ctx δ = 2 * (r₀ : Carrier ctx) + 1 := by
    rw [table_scalar_num, deg]
    push_cast
    rfl
  exact inert_model_weight ids hv hp0 p d S a b s _ δ hp hd odd hb miss
    (action d S a hd τ base) χ param speed exponent cal

#print axioms inert_realizations

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.LiftSubst.Theta
