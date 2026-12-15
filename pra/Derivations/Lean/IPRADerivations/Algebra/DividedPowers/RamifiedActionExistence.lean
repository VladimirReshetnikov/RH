import IPRADerivations.Algebra.DividedPowers.OddMapRamified
import IPRADerivations.Algebra.DividedPowers.TranslatedResidueAction
import IPRADerivations.Algebra.DividedPowers.InitialPolynomialRows
import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.CrtBijection
import IPRADerivations.Foundations.NumeralPrimes
import Mathlib.Data.ZMod.Basic

/-! # Scalar action of a ramified prime-degree coordinate

Reduction determines a nonzero multiplier in the prime field. Pick its
least residue before choosing a table. In each table the initial row of
an integral realization gives all three polynomial codes. -/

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

theorem exists_ramified_action {L : Type*} [CommRing L] [IsDomain L] [IsIntegrallyClosed L]
    {p₀ r : ℕ} {v y : L} {V P : Polynomial L}
    (ρ : L →+* ZMod p₀) (kernel : ∀ x, ρ x = 0 → y ∣ x)
    (first : OddCoordinate v y V P r)
    (prime₀ : p₀.Prime) (degree : 2*r+1 = p₀)
    (twoUnit : IsUnit (2 : L)) (nz : y ≠ 0) (ramified : ρ y = 0)
    (good : IsUnit ((ρ v)^4 - 64))
    (p : PTm n) (hp : Γ ⊢[PRAAx] prime p) (modulus : Γ ⊢[PRAAx] num p₀ ≐ p)
    (odd : Γ ⊢[PRAAx] rem p two ≐ one) :
    ∃ b : PTm n, (Γ ⊢[PRAAx] neg (rem b p ≐ zero)) ∧
      ∀ (k D I R S d a z : PTm n)
        (hq : Γ ⊢[PRAAx] le two (pw p k))
        (hD : Γ ⊢[PRAAx] le one D) (hR : Γ ⊢[PRAAx] lt R (pw (pw p k) D))
        (_hd : Γ ⊢[PRAAx] le one d) (_hi : Γ ⊢[PRAAx] le one I)
        (_size : Γ ⊢[PRAAx] succ I ≐ p)
        (_killed : Γ ⊢[PRAAx] inst2 projectBody z (pairT p I) ≐ coeffZero p I)
        (_hom : Γ ⊢[PRAAx] coeffHom projectBody (pw p k) D R S p I zero zero (pairT p I)),
      let q := pw p k
      let c : TableContext Γ := ⟨q,D,R,S,d,hq,hD,hR⟩
      ∀ φ : L →+* Carrier c, φ v = constantTable c a → φ y = constantTable c z →
        ∃ f : PTm n, Γ ⊢[PRAAx] scalarCurveAction p k D I R S d a z b f := by
  haveI : NeZero p₀ := ⟨prime₀.ne_zero⟩
  haveI : Fact (1 < p₀) := ⟨prime₀.one_lt⟩
  obtain ⟨W, j, _, ids, unit, _, numV, den, vel⟩ :=
    first.ramified_reduction ρ prime₀ degree twoUnit nz ramified good
  refine ⟨num j.val, ?_, ?_⟩
  · have pos := Nat.pos_of_ne_zero (mt (ZMod.val_eq_zero j).mp unit.ne_zero)
    have small := CrtBijection.rem_small (Γ := Γ) (num_pos prime₀.pos) (num_lt j.val_lt)
    ipra_rw [modulus.eqSymm, small] using [rem]
    exact OrderTactics.ne_zero_of_one_le (num_le pos)
  · intro k D I R S d a z hq hD hR hd hi size killed hom q c φ base speed
    obtain ⟨m, A, B, C, ha, hb, ra, rb, rc⟩ := initial_action_rows c hd φ V P W first.v0 first.p0
    refine ⟨_, translated_residue_action (ℓ := 1) ρ kernel (b₀ := j.val) m p k D I I R S zero zero d a z
      (num j.val) A B C hp hq hD hR hd odd hi
      (pw_one_le (le_trans Common.one_le_two hp.andE₁) I) prime₀ modulus (modulus.eqTrans size.eqSymm)
      degree (pow_one p₀).symm (.eqRefl _) killed hom ha hb ((initialHom c hd).comp φ)
      ?_ ?_ ids ra rb rc ?_ den ?_⟩
    · rw [RingHom.comp_apply, base]
      exact row_constant c hd a
    · rw [RingHom.comp_apply, speed]
      exact row_constant c hd z
    · rwa [ZMod.natCast_zmod_val]
    · rwa [ZMod.natCast_zmod_val]

#print axioms exists_ramified_action

end LeanProofs.IPRA.Algebra.DividedPowers.Cleared
