import IPRADerivations.Algebra.DividedPowers.InertActionExistence
import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.CrtBijection
import IPRADerivations.Foundations.NumeralPrimes

/-! # One nonzero sign at every precision

For a full projection of width p²−1, fix the sign as a term before
the coefficient system or precision is chosen. Its residue is nonzero
by the numeral bounds for 1 and p−1. -/

set_option autoImplicit false
set_option maxHeartbeats 2300000
set_option maxRecDepth 7400

namespace LeanProofs.IPRA.Algebra.DividedPowers.Cleared

open_ipra
open LeanProofs.IPRA.Algebra.FiniteSeries
open LeanProofs.IPRA.Algebra
open LeanProofs.IPRA.AnalyticNumberTheory
open Primes (prime)
open Fermat (subst_prime)
open Coefficients
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry sequence subst_sequence sequence_decode)
open LeanProofs.IPRA.Foundations.SequenceComposition (entry_congr sequence_congr_bounded sequence_eq_of_entries)
open DividedPowers.TableRing DividedPowers.OrdinaryRing

open LeanProofs.IPRA.PTm (num)
open RationalMap

variable [Coefficients] {n : ℕ} {Γ : List (Fm PTm n)}

variable [ModularCoefficients] [MonicCoefficients] [CoordinateCoefficients]

open LeanProofs.IPRA.Foundations.NumeralPrimes (num_le num_lt num_pos num_mul)

theorem exists_signed_square_action {L K : Type*} [CommRing L] [IsDomain L]
    [IsIntegrallyClosed L] [CommRing K] [IsDomain K] {p₀ r e δ : ℕ} [CharP K p₀]
    {v y : L} {V P U Q : Polynomial L} {α : K}
    (ρ : L →+* K) (kernel : ∀ x, ρ x = 0 → (p₀ : L) ∣ x)
    (first : OddCoordinate v (p₀ : L) V P r) (second : OddCoordinate v y U Q e)
    (comm : CommuteCoordinates V P U Q r e)
    (prime₀ : p₀.Prime) (degree : 2*r+1 = p₀*p₀)
    (twoUnit : IsUnit (2 : L)) (nz : (p₀ : L) ≠ 0)
    (good : IsUnit ((ρ v)^4 - 64)) (mixed : ρ y = 2 + α)
    (square : α^2 = -(δ : K)) (nonsquare : ¬ IsSquare (-(δ : ZMod p₀)))
    (ne : ρ v ≠ 0) (fixed : ((ρ v)^2)^(p₀*p₀) = (ρ v)^2)
    (p : PTm n) (hp : Γ ⊢[PRAAx] prime p) (modulus : Γ ⊢[PRAAx] num p₀ ≐ p)
    (odd : Γ ⊢[PRAAx] rem p two ≐ one) :
    ∃ b : PTm n, (Γ ⊢[PRAAx] neg (rem b p ≐ zero)) ∧
      ∀ (k D R S d a : PTm n)
        (hq : Γ ⊢[PRAAx] le two (pw p k))
        (hD : Γ ⊢[PRAAx] le one D) (hR : Γ ⊢[PRAAx] lt R (pw (pw p k) D))
        (_hd : Γ ⊢[PRAAx] le one d) (_hk : Γ ⊢[PRAAx] le one k)
        (_size : Γ ⊢[PRAAx] succ D ≐ p*p)
        (_hom : Γ ⊢[PRAAx] coeffHom projectBody (pw p k) D R S p D zero zero (pairT p D)),
      let q := pw p k
      let c : TableContext Γ := ⟨q,D,R,S,d,hq,hD,hR⟩
      let z := coeffScale q D p (coeffUnit q D R S)
      ∀ φ : L →+* Carrier c, φ v = constantTable c a →
        ∃ f : PTm n, Γ ⊢[PRAAx] scalarCurveAction p k D D R S d a z b f := by
  obtain ⟨j, sign, act⟩ :=
    exists_translated_inert_action (Γ := Γ) ρ kernel first second comm prime₀ degree twoUnit nz good
      mixed square nonsquare ne fixed
  refine ⟨num j, ?_, ?_⟩
  · have bound := prime₀.two_le
    have small := CrtBijection.rem_small (Γ := Γ) (num_pos prime₀.pos) (num_lt (a := j) (by omega))
    ipra_rw [modulus.eqSymm, small] using [rem]
    exact OrderTactics.ne_zero_of_one_le (num_le (a := 1) (b := j) (by omega))
  · intro k D R S d a hq hD hR hd hk size hom
    have index : Γ ⊢[PRAAx] num (p₀*p₀) ≐ succ D := by
      refine (num_mul p₀ p₀).eqSymm.eqTrans ?_
      ipra_rw [modulus]
      exact size.eqSymm
    exact act p k D D R S d a (num j) hp hq hD hR hd odd hD (le_refl D) hk modulus index (.eqRefl _) hom

#print axioms exists_signed_square_action

end LeanProofs.IPRA.Algebra.DividedPowers.Cleared
