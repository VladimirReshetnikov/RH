import IPRADerivations.Algebra.DividedPowers.PrincipalTableLift
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullCouplingThetaInertBaseRealization
import Mathlib.Algebra.Field.ZMod

/-! # Inert tests at bounded precision from the ground-ring tangent

A numeral bound on twice the precision suffices to construct a
realization in the base table. The bound is external and may be
chosen independently for each use. -/

set_option autoImplicit false
set_option maxHeartbeats 3500000
set_option maxRecDepth 7400

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.LiftSubst.Theta

open_ipra
open LeanProofs.IPRA.Algebra.FiniteSeries
open LeanProofs.IPRA.Algebra
open LeanProofs.IPRA.Foundations.NumeralPrimes (num_prime num_odd_of_square)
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

/-- All the required tests at one precision for the same parameter code. -/
abbrev inertModelTests (r₀ : ℕ) (Γ : List (Fm PTm n)) (p b d S s : PTm n) : Prop :=
    let δ := num (2*r₀+1)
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
    let φ := packedEvalBody
    let ψ := MonicCoefficients.evenRetraction
    ∃ a β : PTm n,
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
      inertLogResult p d R S V a h (inertLogCoefficient p d R S (L u) a E)

theorem inert_model_of_lifts {L : Type*} [CommRing L] [IsDomain L]
    [IsIntegrallyClosed L] [CharZero L]
    {p₀ r₀ : ℕ} {v : L} {V₀ P₀ : Polynomial L}
    (ρ : L →+* ZMod p₀) (kernel : ∀ x, ρ x = 0 → (p₀ : L) ∣ x)
    (symmetry : TangentCoordinate v (-((2*r₀+1 : ℕ) : L)) V₀ P₀ r₀)
    (prime₀ : p₀.Prime) (twoUnit : IsUnit (2 : L))
    (good : IsUnit (v^4 - 64)) (nonsquare : ¬ IsSquare (-((2*r₀+1 : ℕ) : ZMod p₀))) :
    let p := (num p₀ : PTm n)
    ∃ b : PTm n, (Γ ⊢[PRAAx] neg (rem b p ≐ zero)) ∧
    ∀ d S s : PTm n, (Γ ⊢[PRAAx] le one d) →
    (∀ c : TableContext Γ, c.q = pw p (d+d) → (Γ ⊢[PRAAx] le one c.N) →
      ∃ (φ : L →+* Carrier c) (a : PTm n), φ v = constantTable c a) →
    inertModelTests r₀ Γ p b d S s := by
  intro p
  haveI : Fact p₀.Prime := ⟨prime₀⟩
  obtain ⟨b, hb, tests⟩ := inert_base_realization (Γ := Γ) ρ kernel symmetry prime₀ twoUnit good nonsquare
  refine ⟨b, hb, ?_⟩
  intro d S s hd realize
  unfold inertModelTests
  intro δ k q D u R J r x y α φ ψ
  have hp := num_prime (Γ := Γ) prime₀
  have hq := le_trans hp.andE₁ (le_base_pw (le_trans hd (le_add_right d d)))
  have hD := le_trans Common.one_le_two (MonicBasis.inert_degree p hp.andE₁)
  have hR := weighted_root_lt q p D u (le_trans Common.one_le_two hq) hD
  let ctx : TableContext Γ := ⟨q,D,R,S,d,hq,hD,hR⟩
  obtain ⟨τ, a, base⟩ := realize ctx rfl hd
  exact ⟨a, tests d S a s hd τ base⟩

theorem inert_bounded_model {L : Type*} [CommRing L] [IsDomain L]
    [IsIntegrallyClosed L] [CharZero L]
    {p₀ r₀ : ℕ} {v : L} {V₀ P₀ : Polynomial L}
    (ρ : L →+* ZMod p₀) (kernel : ∀ x, ρ x = 0 → (p₀ : L) ∣ x)
    (symmetry : TangentCoordinate v (-((2*r₀+1 : ℕ) : L)) V₀ P₀ r₀)
    (prime₀ : p₀.Prime) (twoUnit : IsUnit (2 : L))
    (good : IsUnit (v^4 - 64)) (nonsquare : ¬ IsSquare (-((2*r₀+1 : ℕ) : ZMod p₀))) :
    let p := (num p₀ : PTm n)
    ∃ b : PTm n, (Γ ⊢[PRAAx] neg (rem b p ≐ zero)) ∧
    ∀ (d S s : PTm n) (N : ℕ), (Γ ⊢[PRAAx] le one d) → (Γ ⊢[PRAAx] le (d+d) (num N)) →
    inertModelTests r₀ Γ p b d S s := by
  intro p
  haveI : Fact p₀.Prime := ⟨prime₀⟩
  obtain ⟨b, hb, tests⟩ := inert_model_of_lifts (Γ := Γ) ρ kernel symmetry prime₀
    twoUnit good nonsquare
  refine ⟨b, hb, ?_⟩
  intro d S s N hd bound
  apply tests d S s hd
  intro c hq hn
  have nil := nilpotent_of_exponent_bound c (num_prime prime₀).andE₁ (by rw [hq]; exact .eqRefl _) bound
  exact prime_table_lift c ρ kernel (Nat.cast_ne_zero.mpr prime₀.ne_zero) nil hn v

#print axioms inert_model_of_lifts
#print axioms inert_bounded_model

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.LiftSubst.Theta
