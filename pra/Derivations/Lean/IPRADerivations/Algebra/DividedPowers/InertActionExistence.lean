import IPRADerivations.Algebra.DividedPowers.TranslatedInertAction
import IPRADerivations.Algebra.DividedPowers.InitialPolynomialRows

/-! # Existence of the scalar action without given coefficient tables

Choose the sign on the integral model. At each precision take the
initial coefficient of the given ring map, then code the three
polynomials. The resulting action witnesses both the motion and
the leading residue condition. -/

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

theorem exists_translated_inert_action {L M K : Type*} [CommRing L] [IsDomain L]
    [CommRing M] [IsDomain M] [CharZero M]
    [IsIntegrallyClosed L] [CommRing K] [IsDomain K] {p₀ r : ℕ} [CharP K p₀]
    {v : L} {V P : Polynomial L}
    (ρ : L →+* K) (kernel : ∀ x, ρ x = 0 → (p₀ : L) ∣ x)
    (first : OddCoordinate v (p₀ : L) V P r) (aux : InertTangent M v ρ p₀)
    (prime₀ : p₀.Prime) (degree : 2*r+1 = p₀*p₀)
    (twoUnit : IsUnit (2 : L)) (nz : (p₀ : L) ≠ 0)
    (good : IsUnit ((ρ v)^4 - 64))
    (top : V.coeff (p₀*p₀) = 1) :
    ∃ j : ℕ, (j = 1 ∨ j = p₀-1) ∧
      ∀ (p k D I J R S U T d a b : PTm n)
        (_hp : Γ ⊢[PRAAx] prime p) (hq : Γ ⊢[PRAAx] le two (pw p k))
        (hD : Γ ⊢[PRAAx] le one D) (hR : Γ ⊢[PRAAx] lt R (pw (pw p k) D))
        (_hd : Γ ⊢[PRAAx] le one d) (_odd : Γ ⊢[PRAAx] rem p two ≐ one)
        (_hJ : Γ ⊢[PRAAx] le one J) (_hU : Γ ⊢[PRAAx] lt U (pw p J))
        (_short : Γ ⊢[PRAAx] le J D)
        (_hk : Γ ⊢[PRAAx] le one k)
        (_mod : Γ ⊢[PRAAx] num p₀ ≐ p) (_index : Γ ⊢[PRAAx] num (p₀*p₀) ≐ succ I)
        (_lift : Γ ⊢[PRAAx] num j ≐ b)
        (_hom : Γ ⊢[PRAAx] coeffHom projectBody (pw p k) D R S p J U T (pairT p J)),
      let q := pw p k
      let c : TableContext Γ := ⟨q,D,R,S,d,hq,hD,hR⟩
      let z := coeffScale q D p (coeffUnit q D R S)
      ∀ φ : L →+* Carrier c, φ v = constantTable c a →
        ∃ f : PTm n, Γ ⊢[PRAAx] projectedCurveAction p k D I J R S U T d a z b f := by
  obtain ⟨W, j, _, sign, action⟩ :=
    translated_inert_action (Γ := Γ) ρ kernel first aux prime₀ degree twoUnit nz good top
  refine ⟨j, sign, ?_⟩
  intro p k D I J R S U T d a b hp hq hD hR hd odd hJ hU short hk modulus index lift hom q c z φ base
  obtain ⟨m, A, B, C, ha, hb, ra, rb, rc⟩ := initial_action_rows c hd φ V P W first.v0 first.p0
  have base' : ((initialHom c hd).comp φ) v = constantTable c a := by
    rw [RingHom.comp_apply, base]
    exact row_constant c hd a
  exact ⟨_, action m p k D I J R S U T d a b A B C hp hq hD hR hd odd hJ hU short hk modulus index
    lift hom ha hb _ base' ra rb rc⟩

#print axioms exists_translated_inert_action

end LeanProofs.IPRA.Algebra.DividedPowers.Cleared
