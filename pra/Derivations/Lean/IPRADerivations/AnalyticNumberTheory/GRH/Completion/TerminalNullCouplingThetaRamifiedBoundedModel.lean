import IPRADerivations.Algebra.DividedPowers.PrincipalTableLift
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullCouplingThetaRamifiedRealization
import Mathlib.Algebra.Field.ZMod

/-! # Ramified tests at bounded precision from the integral coordinate

A numeral bound on twice the precision suffices to construct a
realization in the base table. The bound is external and may be
chosen independently for each use. -/

set_option autoImplicit false
set_option maxHeartbeats 3700000
set_option maxRecDepth 7400

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.LiftSubst.Theta

open_ipra
open LeanProofs.IPRA.Algebra.FiniteSeries
open Primes (prime)
open Coefficients
open HeckeColengthResidueSums (scalarVector subst_scalarVector)
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry)
open LeanProofs.IPRA.Algebra.DividedPowers
open LeanProofs.IPRA.Algebra.DividedPowers.TableRing
open LeanProofs.IPRA.PTm (num)
open ModularArithmetic (primePowerInverse primitiveSeed)

variable {n : ℕ} {Γ : List (Fm PTm n)}

open LeanProofs.IPRA.Foundations.NumeralPrimes (num_prime num_odd)
open LeanProofs.IPRA.Algebra.DividedPowers.RationalMap

/-- All the required tests at one precision for the same parameter code. -/
abbrev ramifiedModelTests (Γ : List (Fm PTm n)) (p b d S : PTm n) : Prop :=
    let q := pw p (d+d)
    let j := primePowerInverse p (d+d) b
    let I := monus p one
    let D := I+I
    let u := pred q * (j*j)
    let R := weightedRoot q p u
    let F := actionScalar q D R S
    let z := ramifiedAction q D I R S (F b)
    ∃ a A : PTm n,
    let V := scalarVector q D (pred q) (monicMul q D R S (F b) (F b))
    let X := MonicBasis.basis q D one
    let h := monicMul q D R S (generatorPower q D R S I) A
    let w := primitiveSeed p
    Γ ⊢[PRAAx] neg (dvd p w) ⋏ parameterPacket q p D I R S (F u) V ⋏
      monicMul q D R S z z ≐ scalarVector q D (pred q) (F p) ⋏
      curveDilation p d D I R S V a ⋏
      integralTwist p (d+d) D R S d one (primeLift p (d+d) D R S w) (inverseWeight p w)
        (curveSeries p (d+d) D R S X d a h) ⋏
      ramifiedLogResult p d D I R S V a h A

theorem ramified_model_of_lifts {L : Type*} [CommRing L] [IsDomain L] [IsIntegrallyClosed L] [CharZero L]
    {p₀ r : ℕ} {v y : L} {V₀ P₀ : Polynomial L}
    (π : L →+* ZMod p₀) (kernel : ∀ x, π x = 0 → y ∣ x)
    (first : OddCoordinate v y V₀ P₀ r) (prime₀ : p₀.Prime) (degree : 2*r+1 = p₀)
    (twoUnit : IsUnit (2 : L)) (nz : y ≠ 0) (ramified : π y = 0)
    (good : IsUnit ((π v)^4 - 64)) :
    let p := (num p₀ : PTm n)
    ∃ b : PTm n, (Γ ⊢[PRAAx] neg (rem b p ≐ zero)) ∧
    ∀ d S : PTm n, (Γ ⊢[PRAAx] le one d) →
    (∀ c : TableContext Γ, c.q = pw p (d+d) → (Γ ⊢[PRAAx] le one c.N) →
      ∀ z : PTm n, (Γ ⊢[PRAAx] coeffMul c.q c.F c.R c.S z z ≐
        coeffScale c.q c.F (pred c.q) (coeffScale c.q c.F p (coeffUnit c.q c.F c.R c.S))) →
      ∃ (φ : L →+* Carrier c) (a : PTm n),
        φ v = constantTable c a ∧ φ y = constantTable c z) →
    ramifiedModelTests Γ p b d S := by
  intro p
  haveI : Fact p₀.Prime := ⟨prime₀⟩
  obtain ⟨b, hb, tests⟩ := ramified_realization (Γ := Γ) π kernel first prime₀ degree
    twoUnit nz ramified good
  refine ⟨b, hb, ?_⟩
  intro d S hd realize
  unfold ramifiedModelTests
  intro q j I D u R F z
  have hp := num_prime (Γ := Γ) prime₀
  have odd : Γ ⊢[PRAAx] rem p two ≐ one := num_odd ⟨r, degree.symm⟩
  have hk := le_trans hd (le_add_right d d)
  have hq := le_trans hp.andE₁ (le_base_pw hk)
  have width := PhiLower.two_le_odd_prime_sub_one hp odd
  have signed := ramified_signed_action q p I S j b hp.andE₁ hq
    (ModularArithmetic.base_divides_power _ _ hp.andE₁ hk) width
    (ModularArithmetic.prime_power_inverse p (d+d) b hp hk hb)
  let ctx := packetTableContext _ _ _ _ _ _ _ _ d signed.andE₁.andE₁
  obtain ⟨τ, a, base, speed⟩ := realize ctx rfl hd z signed.andE₂
  exact ⟨a, tests d S a hd τ base speed⟩

theorem ramified_bounded_model {L : Type*} [CommRing L] [IsDomain L] [IsIntegrallyClosed L] [CharZero L]
    {p₀ r : ℕ} {v y : L} {V₀ P₀ : Polynomial L}
    (π : L →+* ZMod p₀) (kernel : ∀ x, π x = 0 → y ∣ x)
    (first : OddCoordinate v y V₀ P₀ r) (prime₀ : p₀.Prime) (degree : 2*r+1 = p₀)
    (twoUnit : IsUnit (2 : L)) (src : y^2 = -(p₀ : L))
    (good : IsUnit ((π v)^4 - 64)) :
    let p := (num p₀ : PTm n)
    ∃ b : PTm n, (Γ ⊢[PRAAx] neg (rem b p ≐ zero)) ∧
    ∀ (d S : PTm n) (N : ℕ), (Γ ⊢[PRAAx] le one d) → (Γ ⊢[PRAAx] le (d+d) (num N)) →
    ramifiedModelTests Γ p b d S := by
  intro p
  haveI : Fact p₀.Prime := ⟨prime₀⟩
  have nz : y ≠ 0 := by
    intro eq
    rw [eq, zero_pow (by decide), _root_.eq_neg_iff_add_eq_zero, _root_.zero_add] at src
    exact Nat.cast_ne_zero.mpr prime₀.ne_zero src
  have ramified : π y = 0 := by
    apply sq_eq_zero_iff.mp
    rw [← map_pow, src, map_neg, map_natCast, ZMod.natCast_self, neg_zero]
  obtain ⟨b, hb, tests⟩ := ramified_model_of_lifts (Γ := Γ) π kernel first prime₀ degree
    twoUnit nz ramified good
  refine ⟨b, hb, ?_⟩
  intro d S N hd bound
  apply tests d S hd
  intro c hq hn z sq
  have nil := nilpotent_of_exponent_bound c (num_prime prime₀).andE₁ (by rw [hq]; exact .eqRefl _) bound
  exact ramified_table_lift c π kernel ramified nz src nil hn v z sq

#print axioms ramified_model_of_lifts
#print axioms ramified_bounded_model

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.LiftSubst.Theta
