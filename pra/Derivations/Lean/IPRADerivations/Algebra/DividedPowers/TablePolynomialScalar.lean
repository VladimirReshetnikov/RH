import IPRADerivations.Algebra.DividedPowers.ConstantPowerTest
import IPRADerivations.Algebra.DividedPowers.TableDerivativeFactor
import IPRADerivations.Algebra.FiniteSeries.LogWeightRows
import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.ContractiveIteration
import IPRADerivations.Foundations.NumeralPrimes
import Mathlib.Algebra.Polynomial.AlgebraMap

/-! # Integer polynomials on the scalar subring of a table

Encode −1 by the predecessor of the modulus. The second input of
the code carries this representative while the first varies. Thus
the code preserves congruences even at intermediate moduli. -/

set_option autoImplicit false
set_option maxHeartbeats 210000

namespace LeanProofs.IPRA.Algebra.DividedPowers.TableRing

open_ipra
open LeanProofs.IPRA.Algebra.FiniteSeries
open LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic
open LeanProofs.IPRA.AnalyticNumberTheory.GRH (rem_add_congr rem_mul_congr)
open LeanProofs.IPRA.PTm (num)
open LeanProofs.IPRA.Foundations.NumeralPrimes (subst_num)
open Coefficients Polynomial

variable [Coefficients] [ModularCoefficients] {n : ℕ} {Γ : List (Fm PTm n)} (c : TableContext Γ)

omit [ModularCoefficients] in
theorem table_scalar_add (x y : PTm n) :
    tableScalar c (x+y) = tableScalar c x + tableScalar c y :=
  (constant_table_congr c (scalar_add_vec _ _ _ _ _ (table_modulus_pos c))).trans
    (constant_table_add c _ _)

theorem table_scalar_mul (x y : PTm n) :
    tableScalar c (x*y) = tableScalar c x * tableScalar c y :=
  (constant_table_congr c (scale_mul _ _ _ _ _ (table_modulus_pos c)).eqSymm).trans
    (constant_table_scale c _ _)

theorem table_scalar_residue {x y : PTm n} (h : Γ ⊢[PRAAx] rem x c.q ≐ rem y c.q) :
    tableScalar c x = tableScalar c y :=
  constant_table_congr c (coeff_scale_residue _ _ _ _ _ (table_modulus_pos c) h)

theorem scalar_polynomial_code (P : ℤ[X]) :
    ∃ f : PTm 2, PreservesResidues f ∧ ∀ x : PTm n,
      tableScalar c (inst2 f x (pred c.q)) = aeval (tableScalar c x) P := by
  induction P using Polynomial.induction_on with
  | C a =>
    cases a with
    | ofNat a =>
      refine ⟨num a, ?_, ?_⟩
      · intro k Δ m b x y _ _
        simp only [inst2, subst_num]
        exact .eqRefl _
      · intro x
        simp [inst2, table_scalar_num]
    | negSucc a =>
      refine ⟨var 1 * num (a+1), ?_, ?_⟩
      · intro k Δ m b x y _ _
        simp [inst2]
        exact .eqRefl _
      · intro x
        simp [inst2, table_scalar_mul, table_scalar_neg_one, table_scalar_num]
  | add A B hA hB =>
    obtain ⟨f,hf,fa⟩ := hA
    obtain ⟨g,hg,gb⟩ := hB
    refine ⟨f+g, ?_, ?_⟩
    · intro k Δ m a x y hm h
      simpa only [inst2, PTm.subst_add] using
        rem_add_congr (Common.pos_of_one_le hm) (hf m a x y hm h) (hg m a x y hm h)
    · intro x
      have eq := table_scalar_add c (inst2 f x (pred c.q)) (inst2 g x (pred c.q))
      rw [fa, gb] at eq
      simpa only [inst2, PTm.subst_add, map_add] using eq
  | monomial j a ih =>
    obtain ⟨f,hf,fa⟩ := ih
    refine ⟨f * var 0, ?_, ?_⟩
    · intro k Δ m b x y hm h
      simpa [inst2] using rem_mul_congr (Common.pos_of_one_le hm) (hf m b x y hm h) h
    · intro x
      have eq := table_scalar_mul c (inst2 f x (pred c.q)) x
      rw [fa] at eq
      rw [pow_succ, ← _root_.mul_assoc, map_mul _ (_ * _), aeval_X]
      simpa [inst2] using eq

theorem scalar_fixed_point (p k : PTm n) (hp : Γ ⊢[PRAAx] le one p) (hq : c.q = pw p k)
    (b : ℤ) (H : ℤ[X]) :
    ∃ x : PTm n, tableScalar c x = (b : Carrier c) +
      tableScalar c p * aeval (tableScalar c x) H := by
  obtain ⟨f, hf, eval⟩ := scalar_polynomial_code c H
  obtain ⟨g, _, read⟩ := scalar_polynomial_code c (C b)
  let B := inst2 g zero (pred c.q)
  let x := contraction f p B (pred c.q) k
  have constant : tableScalar c B = (b : Carrier c) := (read zero).trans (aeval_C _ _)
  have fixed : Γ ⊢[PRAAx] rem x c.q ≐ rem (B + p * inst2 f x (pred c.q)) c.q := by
    have h := contraction_fixed f hf p B (pred c.q) k hp
    dsimp only at h
    rw [← hq] at h
    exact h
  refine ⟨x, (table_scalar_residue c fixed).trans ?_⟩
  rw [table_scalar_add, constant, table_scalar_mul, eval]

#print axioms scalar_fixed_point
#print axioms table_scalar_add
#print axioms table_scalar_mul
#print axioms table_scalar_residue
#print axioms scalar_polynomial_code

end LeanProofs.IPRA.Algebra.DividedPowers.TableRing
