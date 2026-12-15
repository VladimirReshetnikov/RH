import IPRADerivations.Algebra.DividedPowers.PolynomialRows
import IPRADerivations.Algebra.DividedPowers.TableThetaInitial
import IPRADerivations.Foundations.FixedSequence

/-! # Realize polynomial coefficients after taking the initial row

The image of a ring map into tables need not consist of constants.
Compose it with the initial coefficient homomorphism. Every image
then has a coefficient code, and a fixed sequence stores the finitely
many rows read by the polynomial evaluator. At zero we can prescribe
the actual code, even if another code represents the same class. -/

set_option autoImplicit false
set_option maxHeartbeats 1200000

namespace LeanProofs.IPRA.Algebra.DividedPowers.TableRing

open_ipra
open LeanProofs.IPRA.Algebra.FiniteSeries
open LeanProofs.IPRA.Foundations.MasterCertificate (entry fixedSequence fixed_sequence_at)

variable [Coefficients] [ModularCoefficients] {n : ℕ} {Γ : List (Fm PTm n)}
variable (c : TableContext Γ) (hn : Γ ⊢[PRAAx] le one c.N)

include hn in
theorem initial_code (x : Carrier c) :
    ∃ a : PTm n, constantTable c a = initialHom c hn x := by
  induction x using table_ind c
  exact ⟨_, rfl⟩

variable {R : Type*} [CommRing R] (φ : R →+* Carrier c)

include hn in
theorem initial_rows_at_zero (P : Polynomial R) (d : ℕ) (a : PTm n)
    (hd : P.natDegree ≤ d) (ha : initialHom c hn (φ (P.coeff 0)) = constantTable c a) :
    ∃ A : PTm n, (Γ ⊢[PRAAx] entry A zero ≐ a) ∧
      PolynomialRows c A d (P.map ((initialHom c hn).comp φ)) := by
  choose code read using fun j : ℕ => initial_code c hn (φ (P.coeff j))
  let r : ℕ → PTm n := fun j => if j = 0 then a else code j
  refine ⟨fixedSequence r (d+1), fixed_sequence_at r (Nat.zero_lt_succ d),
    (Polynomial.natDegree_map_le).trans hd, ?_⟩
  intro j hj
  rw [Polynomial.coeff_map, RingHom.comp_apply]
  refine (constant_table_congr c (fixed_sequence_at r (Nat.succ_le_succ hj))).trans ?_
  by_cases h : j = 0
  · subst j
    exact ha.symm
  · simpa only [r, if_neg h] using read j

include hn in
theorem initial_rows (P : Polynomial R) (d : ℕ) (hd : P.natDegree ≤ d) :
    ∃ A : PTm n, PolynomialRows c A d (P.map ((initialHom c hn).comp φ)) := by
  obtain ⟨a, ha⟩ := initial_code c hn (φ (P.coeff 0))
  obtain ⟨A, _, rows⟩ := initial_rows_at_zero c hn φ P d a hd ha.symm
  exact ⟨A, rows⟩

open Coefficients

include hn in
theorem initial_action_rows (V P W : Polynomial R)
    (hv : V.coeff 0 = 0) (hp : P.coeff 0 = 1) :
    let ψ := (initialHom c hn).comp φ
    ∃ (m : ℕ) (A B C : PTm n),
      (Γ ⊢[PRAAx] entry A zero ≐ coeffZero c.q c.F) ∧
      (Γ ⊢[PRAAx] entry B zero ≐ coeffUnit c.q c.F c.R c.S) ∧
      PolynomialRows c A (m+1) (V.map ψ) ∧ PolynomialRows c B (m+1) ((P^2).map ψ) ∧
      PolynomialRows c C (m+1) ((P*W).map ψ) := by
  let m := max V.natDegree (max (P^2).natDegree (P*W).natDegree)
  obtain ⟨A, ha, ra⟩ := initial_rows_at_zero c hn φ V (m+1) (coeffZero c.q c.F)
    (by unfold m; omega) (by rw [hv, map_zero, map_zero, constant_table_zero])
  obtain ⟨B, hb, rb⟩ := initial_rows_at_zero c hn φ (P^2) (m+1) (coeffUnit c.q c.F c.R c.S)
    (by unfold m; omega) (by rw [Polynomial.coeff_zero_eq_eval_zero, Polynomial.eval_pow,
      ← Polynomial.coeff_zero_eq_eval_zero, hp, _root_.one_pow, map_one, map_one, constant_table_one])
  obtain ⟨C, rc⟩ := initial_rows c hn φ (P*W) (m+1) (by unfold m; omega)
  exact ⟨m, A, B, C, ha, hb, ra, rb, rc⟩

#print axioms initial_action_rows
#print axioms initial_rows_at_zero
#print axioms initial_rows

end LeanProofs.IPRA.Algebra.DividedPowers.TableRing
