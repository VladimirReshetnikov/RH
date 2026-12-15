import IPRADerivations.Algebra.DividedPowers.InitialPolynomialRows
import IPRADerivations.Algebra.DividedPowers.OddMapReduction
import IPRADerivations.Algebra.DividedPowers.OddMapTests
import IPRADerivations.Algebra.DividedPowers.TranslatedRationalAction

/-! # Obtain the motion and theta test of an odd map without row inputs

Read all four polynomials through the same initial coefficient
homomorphism. The theta shift only uses the first derivative of
the denominator at zero. -/

set_option autoImplicit false
set_option maxHeartbeats 1950000
set_option maxRecDepth 7400

namespace LeanProofs.IPRA.Algebra.DividedPowers.Cleared

open_ipra
open LeanProofs.IPRA.Algebra.FiniteSeries
open LeanProofs.IPRA.AnalyticNumberTheory
open Primes (prime)
open Coefficients
open LeanProofs.IPRA.PTm (num)
open LeanProofs.IPRA.Foundations.MasterCertificate (entry)
open TableRing OrdinaryRing RationalMap

variable [Coefficients] [ModularCoefficients] [MonicCoefficients] [CoordinateCoefficients]
  {n : ℕ} {Γ : List (Fm PTm n)}

theorem exists_translated_odd_tests {L : Type*} [CommRing L] {v y : L} {V P W : Polynomial L} {r : ℕ}
    (ids : OddIdentities v y V P W r) (hv : V.coeff 0 = 0) (hp0 : P.coeff 0 = 1)
    (p k D R S d a z δ e : PTm n)
    (hp : Γ ⊢[PRAAx] prime p) (hq : Γ ⊢[PRAAx] le two (pw p k))
    (hD : Γ ⊢[PRAAx] le one D) (hR : Γ ⊢[PRAAx] lt R (pw (pw p k) D))
    (hd : Γ ⊢[PRAAx] le one d) (odd : Γ ⊢[PRAAx] rem p two ≐ one) :
    let q := pw p k
    let c : TableContext Γ := ⟨q,D,R,S,d,hq,hD,hR⟩
    let Y := translatedCoordinate p k D R S d a
    ∀ φ : L →+* Carrier c, φ v = constantTable c a → φ y = constantTable c z →
      tableScalar c δ = 2 * (r : Carrier c) + 1 →
      constantTable c e = 2 * φ (P.coeff 1) →
      ∃ g t T : PTm n, (Γ ⊢[PRAAx] jetRescale q D R S (succ d) z Y ≐ evalJet q D R S d (succ d) Y g) ∧
        (Γ ⊢[PRAAx] entry T zero ≐ coeffUnit q D R S) ∧
        curveThetaTest c a (coeffZero q D) z δ t T (constantTable c e) := by
  intro q c Y φ base speed degree shift
  let ψ := (initialHom c hd).comp φ
  obtain ⟨m, A, B, C, ha, hb, ra, rb, rc⟩ := initial_action_rows c hd φ V P W hv hp0
  obtain ⟨T, ht, rt⟩ := initial_rows_at_zero c hd φ P (P.natDegree+2) (coeffUnit q D R S)
    (by omega) (by rw [hp0, map_one, map_one]; rfl)
  have id := ids.map ψ
  have atBase : ψ v = constantTable c a := by
    rw [RingHom.comp_apply, base]
    exact row_constant c hd a
  have atSpeed : ψ y = constantTable c z := by
    rw [RingHom.comp_apply, speed]
    exact row_constant c hd z
  rw [atBase, atSpeed] at id
  have atShift : constantTable c e = 2 * (P.map ψ).coeff 1 := by
    rw [Polynomial.coeff_map, RingHom.comp_apply, ← map_ofNat (initialHom c hd) 2,
      ← map_mul, ← shift]
    exact (row_constant c hd e).symm
  rw [Polynomial.map_pow] at rb
  rw [Polynomial.map_mul] at rc
  have tests := odd_identity_tests δ (constantTable c e) id ra rb rc rt ha hb degree atShift
  exact ⟨_, _, T, translated_rational_action p k D R S d a z (num m) A B C
    hp hq hD hR hd odd ha hb tests.1, ht, tests.2⟩

#print axioms exists_translated_odd_tests

end LeanProofs.IPRA.Algebra.DividedPowers.Cleared
