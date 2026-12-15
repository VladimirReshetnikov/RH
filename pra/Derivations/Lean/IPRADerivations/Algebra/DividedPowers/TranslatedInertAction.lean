import IPRADerivations.Algebra.DividedPowers.OddMapInertExtension
import IPRADerivations.Algebra.DividedPowers.TranslatedResidueAction
import IPRADerivations.Algebra.FiniteSeries.ProjectDivisibleScale

/-! # The iPRA action test from two integral coordinates

First determine the sign over the model, before choosing the
precision or any coefficient tables. For that sign use the same
three tables in the motion and residue calculations. -/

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

theorem translated_inert_action {L M K : Type*} [CommRing L] [IsDomain L]
    [CommRing M] [IsDomain M] [CharZero M]
    [IsIntegrallyClosed L] [CommRing K] [IsDomain K] {p₀ r : ℕ} [CharP K p₀]
    {v : L} {V P : Polynomial L}
    (ρ : L →+* K) (kernel : ∀ x, ρ x = 0 → (p₀ : L) ∣ x)
    (first : OddCoordinate v (p₀ : L) V P r) (aux : InertTangent M v ρ p₀)
    (prime₀ : p₀.Prime) (degree : 2*r+1 = p₀*p₀)
    (twoUnit : IsUnit (2 : L)) (nz : (p₀ : L) ≠ 0)
    (good : IsUnit ((ρ v)^4 - 64))
    (top : V.coeff (p₀*p₀) = 1) :
    ∃ (W : Polynomial L) (j : ℕ), jacobian V P = Polynomial.C (p₀ : L) * W ∧
      (j = 1 ∨ j = p₀-1) ∧
      ∀ (m : ℕ) (p k D I J R S U T d a b A B C : PTm n)
        (_hp : Γ ⊢[PRAAx] prime p) (hq : Γ ⊢[PRAAx] le two (pw p k))
        (hD : Γ ⊢[PRAAx] le one D) (hR : Γ ⊢[PRAAx] lt R (pw (pw p k) D))
        (_hd : Γ ⊢[PRAAx] le one d) (_odd : Γ ⊢[PRAAx] rem p two ≐ one)
        (_hJ : Γ ⊢[PRAAx] le one J) (_hU : Γ ⊢[PRAAx] lt U (pw p J))
        (_short : Γ ⊢[PRAAx] le J D)
        (_hk : Γ ⊢[PRAAx] le one k)
        (_mod : Γ ⊢[PRAAx] num p₀ ≐ p) (_index : Γ ⊢[PRAAx] num (p₀*p₀) ≐ succ I)
        (_lift : Γ ⊢[PRAAx] num j ≐ b)
        (_hom : Γ ⊢[PRAAx] coeffHom projectBody (pw p k) D R S p J U T (pairT p J))
        (_hA : Γ ⊢[PRAAx] entry A zero ≐ coeffZero (pw p k) D)
        (_hB : Γ ⊢[PRAAx] entry B zero ≐ coeffUnit (pw p k) D R S),
      let q := pw p k
      let c : TableContext Γ := ⟨q,D,R,S,d,hq,hD,hR⟩
      let z := coeffScale q D p (coeffUnit q D R S)
      ∀ φ : L →+* Carrier c, φ v = constantTable c a →
        PolynomialRows c A (m+1) (V.map φ) → PolynomialRows c B (m+1) ((P^2).map φ) →
        PolynomialRows c C (m+1) ((P*W).map φ) →
        (Γ ⊢[PRAAx] projectedCurveAction p k D I J R S U T d a z b
          (polynomialMapAction q D R S d a (num m) A B C)) := by
  have zeroSpeed : ρ (p₀ : L) = 0 := by rw [map_natCast, CharP.cast_eq_zero K p₀]
  obtain ⟨W, j, jac, ids, sign, numV, den, vel⟩ :=
    first.inert_sign_of_tangent aux prime₀ degree twoUnit nz zeroSpeed good top
  refine ⟨W, j, jac, sign, ?_⟩
  intro m p k D I J R S U T d a b A B C hp hq hD hR hd odd hJ hU short hk modulus index lift hom hA hB
    q c z φ base ra rb rc
  have killed := project_modulus_scale p q D J (coeffUnit q D R S)
    (le_trans Common.one_le_two hp.andE₁) (le_trans Common.one_le_two hq)
    (ModularArithmetic.base_divides_power p k hp.andE₁ hk) short
  have speed : φ (p₀ : L) = constantTable c z := by
    rw [map_natCast, ← table_scalar_num c]
    exact constant_table_congr c (by unfold z; ipra_rw [modulus] using [subst_coeffScale])
  exact translated_residue_action ρ kernel m p k D I J R S U T d a z b A B C hp hq hD hR hd odd hJ hU
    prime₀ modulus index degree (sq p₀).symm lift killed hom hA hB φ base speed ids ra rb rc
    numV den vel

#print axioms translated_inert_action

end LeanProofs.IPRA.Algebra.DividedPowers.Cleared
