import IPRADerivations.Algebra.DividedPowers.TranslatedFrobeniusAction
import IPRADerivations.Algebra.DividedPowers.OddMapResidue

/-! # Use a residue calculation before passing to the coded action

The source model maps to the derivative tables. The residue map need
only detect divisibility by the speed. Once the projected action kills
that speed, the three polynomial shapes follow by coefficient transfer.
The leading multiplier is represented by a fixed natural number. -/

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

theorem translated_residue_action {L K : Type*} [CommRing L] [CommRing K]
    {v y : L} {V P W : Polynomial L} (ρ : L →+* K)
    (kernel : ∀ x, ρ x = 0 → y ∣ x) {b₀ : ℕ}
    {p₀ ν r ℓ : ℕ} (m : ℕ)
    (p k D I R S d a z b A B C : PTm n)
    (hp : Γ ⊢[PRAAx] prime p) (hq : Γ ⊢[PRAAx] le two (pw p k))
    (hD : Γ ⊢[PRAAx] le one D) (hR : Γ ⊢[PRAAx] lt R (pw (pw p k) D))
    (hd : Γ ⊢[PRAAx] le one d) (odd : Γ ⊢[PRAAx] rem p two ≐ one)
    (hi : Γ ⊢[PRAAx] le one I) (prime₀ : p₀.Prime)
    (modulus : Γ ⊢[PRAAx] num p₀ ≐ p) (index : Γ ⊢[PRAAx] num ν ≐ succ I)
    (degree : 2*r+1 = ν) (power : ν = p₀^ℓ)
    (lift : Γ ⊢[PRAAx] num b₀ ≐ b)
    (killed : Γ ⊢[PRAAx] inst2 projectBody z (pairT p I) ≐ coeffZero p I)
    (hom : Γ ⊢[PRAAx] coeffHom projectBody (pw p k) D R S p I zero zero (pairT p I))
    (hA : Γ ⊢[PRAAx] entry A zero ≐ coeffZero (pw p k) D)
    (hB : Γ ⊢[PRAAx] entry B zero ≐ coeffUnit (pw p k) D R S) :
    let q := pw p k
    let c : TableContext Γ := ⟨q,D,R,S,d,hq,hD,hR⟩
    ∀ φ : L →+* Carrier c, φ v = constantTable c a → φ y = constantTable c z →
      OddIdentities v y V P W r →
      PolynomialRows c A (m+1) (V.map φ) → PolynomialRows c B (m+1) ((P^2).map φ) →
      PolynomialRows c C (m+1) ((P*W).map φ) →
      V.map ρ = Polynomial.C ((b₀ : K)^2) * Polynomial.X^ν → P.map ρ = 1 →
      W.map ρ = Polynomial.C (b₀ : K) * H (Polynomial.C (ρ v)) Polynomial.X ^ r →
      (Γ ⊢[PRAAx] scalarCurveAction p k D I R S d a z b
        (polynomialMapAction q D R S d a (num m) A B C)) := by
  intro q c φ base speed ids ra rb rc numV den vel
  let hr := pw_one_le (le_trans Common.one_le_two hp.andE₁) I
  let t : TableContext Γ := ⟨p,I,zero,zero,d,hp.andE₁,hi,hr⟩
  let N := succ d
  let s := atLength c N
  let u := atLength t N
  let F := jetMapHom s t projectBody (pairT p I) hom
  let G := F.comp (initialJet c N hd)
  let ψ := G.comp φ
  have reduce (r : L) (w : PTm n) (h : φ r = constantTable c w) :
      ψ r = F (constant s w) := by
    change F (initialJet c N hd (φ r)) = _
    rw [h, initialJet_constant]
  have hy : ψ y = 0 := by
    rw [reduce y z speed, jetMapHom_constant]
    exact (constant_congr u killed).trans (constant_empty u)
  have hb : ψ (b₀ : L) = constant u (coeffScale p I b (coeffUnit p I zero zero)) := by
    rw [map_natCast]
    have eq := congrArg (initialJet t N hd) (table_scalar_num t b₀)
    rw [map_natCast, tableScalar, initialJet_constant] at eq
    exact eq.symm.trans (constant_congr u (by ipra_rw [lift] using [subst_coeffScale]))
  obtain ⟨va, vb, vc⟩ := transfer_frobenius_shape (l := (b₀ : L)) (a := v) ρ ψ kernel hy
    (by simpa only [map_natCast] using numV) den (by simpa only [map_natCast] using vel)
  rw [hb] at va
  rw [hb, reduce v a base] at vc
  have motion := ids.map φ
  rw [base, speed] at motion
  rw [Polynomial.map_pow] at rb
  rw [Polynomial.map_mul] at rc
  refine translated_frobenius_action m p k D I R S d a z b A B C hp hq hD hR hd odd hi
    prime₀ modulus index degree power hom hA hB _ _ _ motion ra rb rc ?_ ?_ ?_
  · rw [Polynomial.map_map]
    exact va
  · rw [Polynomial.map_map]
    exact vb
  · rw [Polynomial.map_map]
    exact vc

#print axioms translated_residue_action

end LeanProofs.IPRA.Algebra.DividedPowers.Cleared
