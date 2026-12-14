import IPRADerivations.Algebra.DividedPowers.TableChainRule
import IPRADerivations.Core.OrderTactics

/-! # Fixed-degree polynomials in the divided-power table ring

Read a polynomial with a fixed degree bound as an ordinary ring expression.
To substitute a coefficient formula, only its rows through the given degree
are needed. The derivative at degree d reads the original rows 1 through d + 1. -/

set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option maxRecDepth 7400

namespace LeanProofs.IPRA.Algebra.DividedPowers.TableRing

open_ipra
open LeanProofs.IPRA.PTm (num)
open LeanProofs.IPRA.Algebra.FiniteSeries
open LeanProofs.IPRA.Foundations.MasterCertificate (entry)
open Coefficients

section Polynomial

variable {R : Type*} [CommRing R]

/-- Evaluate the rows through degree d, including the constant term. -/
def finiteValue (r : ℕ → R) (x : R) : ℕ → R
  | 0 => r 0
  | d + 1 => finiteValue r x d + r (d + 1) * x ^ (d + 1)

theorem finiteValue_congr (x : R) (d : ℕ) {r s : ℕ → R} (h : ∀ j, j ≤ d → r j = s j) :
    finiteValue r x d = finiteValue s x d := by
  induction d with
  | zero => exact h 0 (Nat.le_refl _)
  | succ d ih =>
    rw [finiteValue, finiteValue, ih (fun j hj => h j (Nat.le_succ_of_le hj)), h _ (Nat.le_refl _)]

end Polynomial

variable [Coefficients] {n : ℕ} {Γ : List (Fm PTm n)} (c : TableContext Γ)

/-- The j-th raw coefficient read as a constant in the table ring. -/
def rowValue (A : PTm n) (j : ℕ) : Carrier c :=
  ofTable c (jetConst c.q c.F c.N (entry A (num j)))

variable [ModularCoefficients]

theorem of_table_power_num (x : PTm n) (d : ℕ) :
    ofTable c (tablePower c.q c.F c.R c.S (succ c.N) x (num d)) = ofTable c x ^ d := by
  induction d with
  | zero =>
    rw [num, of_table_congr c (table_power_zero _ _ _ _ _ _), of_table_unit_long c _ (le_succ_self _),
      _root_.pow_zero]
  | succ d ih =>
    rw [num, of_table_congr c (table_power_succ _ _ _ _ _ _ _),
      of_table_mul_long c _ _ _ (le_succ_self _), ih, _root_.pow_succ]

theorem of_table_finite (x A : PTm n) (d : ℕ) :
    ofTable c (evalTable c.q c.F c.R c.S (num d) (succ c.N) x A) =
      finiteValue (rowValue c A) (ofTable c x) d := by
  unfold evalTable
  induction d with
  | zero =>
    rw [of_table_congr c (table_taylor_succ _ _ _ _ _ _ _ _), of_table_add_long c _ _ _ (le_succ_self _),
      of_table_act_long c _ _ _ (le_succ_self _), of_table_power_num, _root_.pow_zero, _root_.mul_one,
      num, of_table_congr c (table_taylor_zero _ _ _ _ _ _ _), of_table_zero_long c _ (le_succ_self _),
      _root_.zero_add]
    rfl
  | succ d ih =>
    rw [of_table_congr c (table_taylor_succ _ _ _ _ _ _ _ _), of_table_add_long c _ _ _ (le_succ_self _),
      of_table_act_long c _ _ _ (le_succ_self _), of_table_power_num, num, ih]
    rfl

theorem of_table_const_scale_num_succ (a : PTm n) (j : ℕ) :
    ofTable c (jetConst c.q c.F c.N (coeffScale c.q c.F (succ (num j)) a)) =
      ((j : Carrier c) + 1) * ofTable c (jetConst c.q c.F c.N a) := by
  induction j with
  | zero =>
    rw [show succ (num 0 : PTm n) = one from rfl, of_table_const_scale_one, Nat.cast_zero,
      _root_.zero_add, _root_.one_mul]
  | succ j ih =>
    rw [num, of_table_const_scale_succ, Nat.cast_succ, _root_.add_mul, _root_.one_mul, ih]

theorem rowValue_derivative (A : PTm n) {j d : ℕ} (h : j ≤ d) :
    rowValue c (polyDerivative c.q c.F (succ (num d)) A) j =
      ((j : Carrier c) + 1) * rowValue c A (j + 1) := by
  have hi := Common.lt_succ_of_le (OrderTactics.num_le_num (n := n) (Γ := Γ) h)
  unfold rowValue
  rw [num, ← of_table_const_scale_num_succ]
  apply of_table_congr
  ipra_rw [poly_derivative_at _ _ _ _ _ hi] using [subst_jetConst]

theorem of_table_finite_derivative (x A : PTm n) (d : ℕ) :
    ofTable c (evalTable c.q c.F c.R c.S (num d) (succ c.N) x
      (polyDerivative c.q c.F (succ (num d)) A)) =
    finiteValue (fun j => ((j : Carrier c) + 1) * rowValue c A (j + 1)) (ofTable c x) d := by
  rw [of_table_finite]
  exact finiteValue_congr _ _ (fun _ hj => rowValue_derivative c A hj)

theorem of_table_finite_of_rows (x A : PTm n) (d : ℕ) (r : ℕ → Carrier c)
    (h : ∀ j, j ≤ d → rowValue c A j = r j) :
    ofTable c (evalTable c.q c.F c.R c.S (num d) (succ c.N) x A) =
      finiteValue r (ofTable c x) d :=
  (of_table_finite c x A d).trans (finiteValue_congr _ _ h)

theorem of_table_finite_derivative_of_rows (x A : PTm n) (d : ℕ) (r : ℕ → Carrier c)
    (h : ∀ j, j ≤ d + 1 → rowValue c A j = r j) :
    ofTable c (evalTable c.q c.F c.R c.S (num d) (succ c.N) x
      (polyDerivative c.q c.F (succ (num d)) A)) =
    finiteValue (fun j => ((j : Carrier c) + 1) * r (j + 1)) (ofTable c x) d := by
  rw [of_table_finite_derivative]
  exact finiteValue_congr _ _ (fun j hj => congrArg (_ * ·) (h (j + 1) (Nat.succ_le_succ hj)))

#print axioms finiteValue_congr
#print axioms of_table_power_num
#print axioms of_table_finite
#print axioms of_table_const_scale_num_succ
#print axioms rowValue_derivative
#print axioms of_table_finite_derivative
#print axioms of_table_finite_of_rows
#print axioms of_table_finite_derivative_of_rows

end LeanProofs.IPRA.Algebra.DividedPowers.TableRing
