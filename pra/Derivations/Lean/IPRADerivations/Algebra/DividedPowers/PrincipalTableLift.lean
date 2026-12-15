import IPRADerivations.Algebra.PrincipalResidueLift
import IPRADerivations.Algebra.DividedPowers.InitialPolynomialRows
import IPRADerivations.Algebra.DividedPowers.TableDerivativeFactor
import IPRADerivations.AnalyticNumberTheory.ArithmeticFunctions.Mangoldt.WeightedMangoldt

/-! # Realizing a principal residue ring at bounded precision

A numeral bound on the exponent makes p nilpotent in the table
ring. After lifting, take the initial coefficient to represent the
parameter by a constant, keeping the prescribed speed unchanged. -/

set_option autoImplicit false
set_option maxHeartbeats 1400000

namespace LeanProofs.IPRA.Algebra.DividedPowers.TableRing

open_ipra
open LeanProofs.IPRA.Algebra.FiniteSeries
open LeanProofs.IPRA.AnalyticNumberTheory.WeightedMangoldt (pw_dvd_pw)
open LeanProofs.IPRA.PTm (num)
open Coefficients

variable [Coefficients] [ModularCoefficients] {n : ℕ} {Γ : List (Fm PTm n)}
  (c : TableContext Γ) {p N : ℕ}

theorem nilpotent_numeral (div : Γ ⊢[PRAAx] dvd c.q (num (p^N))) :
    IsNilpotent (p : Carrier c) := by
  refine ⟨N, ?_⟩
  rw [← Nat.cast_pow, ← table_scalar_num]
  exact (constant_table_congr c (ModularCoefficients.coeff_scale_dvd _ _ _ _
    (table_modulus_pos c) div)).trans (constant_table_zero c)

theorem nilpotent_of_exponent_bound {k : PTm n}
    (hp : Γ ⊢[PRAAx] le two (num p)) (hq : Γ ⊢[PRAAx] c.q ≐ pw (num p) k)
    (bound : Γ ⊢[PRAAx] le k (num N)) : IsNilpotent (p : Carrier c) := by
  apply nilpotent_numeral (N := N)
  ipra_rw [hq, (pw_numeral p N).eqSymm] using [dvd]
  exact pw_dvd_pw hp bound

variable {L : Type*} [CommRing L] [IsDomain L] [NeZero p]

theorem prime_table_lift (π : L →+* ZMod p) (kernel : ∀ x, π x = 0 → (p : L) ∣ x)
    (nz : (p : L) ≠ 0) (nil : IsNilpotent (p : Carrier c))
    (hd : Γ ⊢[PRAAx] le one c.N) (v : L) :
    ∃ (φ : L →+* Carrier c) (a : PTm n), φ v = constantTable c a := by
  obtain ⟨τ⟩ := PrincipalResidue.lift_prime π kernel nz nil
  obtain ⟨a, ha⟩ := initial_code c hd (τ v)
  exact ⟨(initialHom c hd).comp τ, a, ha.symm⟩

theorem ramified_table_lift {y : L} (π : L →+* ZMod p)
    (kernel : ∀ x, π x = 0 → y ∣ x) (zero : π y = 0) (nz : y ≠ 0)
    (src : y^2 = -(p : L)) (nil : IsNilpotent (p : Carrier c))
    (hd : Γ ⊢[PRAAx] le one c.N) (v : L) (z : PTm n)
    (sq : Γ ⊢[PRAAx] coeffMul c.q c.F c.R c.S z z ≐
      coeffScale c.q c.F (pred c.q) (coeffScale c.q c.F (num p) (coeffUnit c.q c.F c.R c.S))) :
    ∃ (φ : L →+* Carrier c) (a : PTm n),
      φ v = constantTable c a ∧ φ y = constantTable c z := by
  have dst : constantTable c z ^ 2 = -(p : Carrier c) := by
    rw [_root_.sq, ← constant_table_mul, constant_table_congr c sq, ← table_scalar_num]
    exact of_table_const_neg c _
  obtain ⟨τ, speed⟩ := PrincipalResidue.lift_negative_square π kernel zero nz src dst nil
  obtain ⟨a, ha⟩ := initial_code c hd (τ v)
  refine ⟨(initialHom c hd).comp τ, a, ha.symm, ?_⟩
  rw [RingHom.comp_apply, speed]
  exact row_constant c hd z

#print axioms nilpotent_numeral
#print axioms nilpotent_of_exponent_bound
#print axioms prime_table_lift
#print axioms ramified_table_lift

end LeanProofs.IPRA.Algebra.DividedPowers.TableRing
