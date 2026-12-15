import IPRADerivations.Algebra.DividedPowers.TableFinite
import Mathlib.Algebra.Polynomial.Derivative
import Mathlib.Algebra.Polynomial.Eval.Degree

/-! # Realizing fixed-degree polynomials by rows of a coded table

Only the coefficients through the given bound are read. Differentiating
the code lowers that bound by one, so the same lemma applies again to
the second derivative. -/

set_option autoImplicit false
set_option maxHeartbeats 1000000
set_option maxRecDepth 7200

namespace LeanProofs.IPRA.Algebra.DividedPowers.TableRing

theorem finiteValue_eval {R : Type*} [CommRing R] (P : Polynomial R) (x : R) (d : ℕ)
    (hd : P.natDegree ≤ d) : finiteValue P.coeff x d = P.eval x := by
  rw [Polynomial.eval_eq_sum_range' (Nat.lt_succ_of_le hd)]
  clear hd
  induction d with
  | zero => simp [finiteValue]
  | succ d ih => rw [finiteValue, Finset.sum_range_succ, ih]

open_ipra
open LeanProofs.IPRA.PTm (num)
open LeanProofs.IPRA.Algebra.FiniteSeries

variable [Coefficients] [ModularCoefficients] {n : ℕ} {Γ : List (Fm PTm n)}

structure PolynomialRows (c : TableContext Γ) (A : PTm n) (d : ℕ) (P : Polynomial (Carrier c)) : Prop where
  degree : P.natDegree ≤ d
  row : ∀ j, j ≤ d → rowValue c A j = P.coeff j

namespace PolynomialRows

variable {c : TableContext Γ} {A : PTm n} {d : ℕ} {P : Polynomial (Carrier c)}

theorem eval (h : PolynomialRows c A d P) (x : PTm n) :
    ofTable c (evalTable c.q c.F c.R c.S (num d) (succ c.N) x A) = P.eval (ofTable c x) :=
  (of_table_finite_of_rows c x A d P.coeff h.row).trans (finiteValue_eval P _ d h.degree)

theorem derivative (h : PolynomialRows c A (d+1) P) :
    PolynomialRows c (polyDerivative c.q c.F (succ (num d)) A) d (Polynomial.derivative P) := by
  have hd := h.degree
  refine ⟨(Polynomial.natDegree_derivative_le P).trans (by omega), ?_⟩
  intro j hj
  rw [rowValue_derivative c A hj, h.row _ (Nat.succ_le_succ hj), Polynomial.coeff_derivative,
    _root_.mul_comm]

#print axioms eval
#print axioms derivative

end PolynomialRows
end LeanProofs.IPRA.Algebra.DividedPowers.TableRing
