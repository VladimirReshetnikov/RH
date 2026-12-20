import Mathlib.Algebra.Polynomial.Eval.SMul
import Mathlib.Algebra.Polynomial.OfFn
import Mathlib.LinearAlgebra.FiniteDimensional.Basic
import Mathlib.RingTheory.RootsOfUnity.Complex

/-!
# Sampling polynomials at roots of unity

The powers of a primitive root of order H + 1 determine all polynomials of
degree at most H. Evaluating coefficient vectors at those points is an
invertible linear map, so it preserves independence of any family of vectors.
-/

namespace LeanProofs.IPRA.Analysis.RootsOfUnitySampling

open scoped BigOperators

set_option autoImplicit false

/-- The node at index `j` is a power of one primitive root of order `H+1`. -/
noncomputable def unitNode (H : ℕ) (j : Fin (H+1)) : ℂ :=
  Complex.exp (2 * Real.pi * Complex.I / (H+1 : ℕ)) ^ j.val

private theorem primitive_base (H : ℕ) :
    IsPrimitiveRoot (Complex.exp (2 * Real.pi * Complex.I / (H+1 : ℕ))) (H+1) :=
  Complex.isPrimitiveRoot_exp _ (Nat.succ_ne_zero _)

/-- The number of distinct nodes is exactly the number of kept coefficients. -/
theorem unit_node_injective (H : ℕ) : Function.Injective (unitNode H) := by
  intro i j same
  exact Fin.ext ((primitive_base H).pow_inj i.isLt j.isLt same)

/-- Powers of the nodes still have norm one after mapping to any normed field. -/
theorem mapped_unit_node_power_norm {K : Type*} [NormedField K] (f : ℂ →+* K)
    (H : ℕ) (j : Fin (H+1)) (e : ℕ) : ‖f ((unitNode H j) ^ e)‖ = 1 := by
  have finite : IsOfFinOrder (unitNode H j) :=
    ((primitive_base H).isOfFinOrder (Nat.succ_ne_zero H)).pow (n := j.val)
  exact (f.toMonoidHom.isOfFinOrder (finite.pow (n := e))).norm_eq_one

/-- Samples at all H + 1 nodes determine a polynomial of degree at most H. -/
theorem polynomial_eq_of_unit_samples (H : ℕ) (p q : Polynomial ℂ)
    (hp : p.natDegree ≤ H) (hq : q.natDegree ≤ H)
    (agree : ∀ j : Fin (H+1), p.eval (unitNode H j) = q.eval (unitNode H j)) : p = q := by
  apply Polynomial.eq_of_natDegree_lt_card_of_eval_eq p q (unit_node_injective H) agree
  rw [Fintype.card_fin]
  exact Nat.lt_succ_of_le (max_le hp hq)

/-- Evaluate a whole coefficient vector simultaneously at all the unit nodes. -/
noncomputable def unitSampleMap (H : ℕ) : (Fin (H+1) → ℂ) →ₗ[ℂ] (Fin (H+1) → ℂ) :=
  LinearMap.pi (fun j => (Polynomial.leval (unitNode H j)).comp (Polynomial.ofFn (H+1)))

/-- Evaluating on the complete unit-node grid preserves and recovers the entire coefficient vector. -/
theorem unit_sample_map_injective (H : ℕ) : Function.Injective (unitSampleMap H) := by
  intro a b he
  classical
  apply Polynomial.injective_ofFn (R := ℂ) (H+1)
  refine polynomial_eq_of_unit_samples H _ _ ?_ ?_ (fun j => congrFun he j)
  · exact Nat.le_of_lt_succ (Polynomial.ofFn_natDegree_lt (Nat.succ_pos _) a)
  · exact Nat.le_of_lt_succ (Polynomial.ofFn_natDegree_lt (Nat.succ_pos _) b)

/-- The square table of unit samples is an invertible change of coordinates. -/
noncomputable def unitSampleEquiv (H : ℕ) : (Fin (H+1) → ℂ) ≃ₗ[ℂ] (Fin (H+1) → ℂ) :=
  LinearEquiv.ofInjectiveEndo (unitSampleMap H) (unit_sample_map_injective H)

/-- The map uses the literal finite sum of the original coefficients times powers of the node. -/
theorem unit_sample_map_at (H : ℕ) (a : Fin (H+1) → ℂ) (j : Fin (H+1)) :
    unitSampleMap H a j = ∑ i : Fin (H+1), a i * unitNode H j ^ i.val := by
  classical
  change (Polynomial.ofFn (H+1) a).eval (unitNode H j) = _
  simp only [Polynomial.ofFn_eq_sum_monomial, Polynomial.eval_finsetSum, Polynomial.eval_monomial]

/-- Sampling preserves linear independence of coefficient vectors. -/
theorem linearIndependent_unit_samples {ι : Type*} (H : ℕ) {a : ι → Fin (H+1) → ℂ}
    (h : LinearIndependent ℂ a) :
    LinearIndependent ℂ (fun i j => ∑ k : Fin (H+1), a i k * unitNode H j ^ k.val) := by
  simp_rw [← unit_sample_map_at]
  exact h.map' (unitSampleMap H) (LinearMap.ker_eq_bot_of_injective (unit_sample_map_injective H))

end LeanProofs.IPRA.Analysis.RootsOfUnitySampling
