import IPRADerivations.Algebra.PolynomialTop
import IPRADerivations.Algebra.PolynomialHomogeneousRows
import Mathlib.Algebra.Polynomial.BigOperators

/-! # Leading terms under homogeneous substitution

If the numerator has strictly higher degree than the denominator,
only the last term contributes to the top row of the substitution. -/

set_option autoImplicit false

namespace LeanProofs.IPRA.Algebra.PolynomialTop

open Polynomial Finset

variable {R : Type*} [CommRing R] {U W : R[X]} {m : ℕ} {a : R}

theorem pow (h : PolynomialTop U m a) (d : ℕ) : PolynomialTop (U^d) (d*m) (a^d) := by
  induction d with
  | zero => simpa using (constant (1 : R))
  | succ d ih =>
    rw [pow_succ, pow_succ, Nat.succ_mul]
    exact ih.mul h

theorem homogeneous (h : PolynomialTop U m a) (hw : W.natDegree < m)
    (P : R[X]) (d : ℕ) :
    PolynomialTop (homogeneousSubst P U W d) (d*m) (P.coeff d * a^d) := by
  unfold homogeneousSubst
  rw [sum_range_succ, Nat.sub_self, pow_zero, mul_one]
  have lowTerm (i : ℕ) (hi : i ∈ range d) :
      (C (P.coeff i) * U^i * W^(d-i)).natDegree < d*m := by
    have lt := mem_range.mp hi
    have hu := (natDegree_C_mul_le (P.coeff i) (U^i)).trans (h.pow i).bound
    apply lt_of_le_of_lt (natDegree_mul_le_of_le hu natDegree_pow_le)
    calc
      i*m + (d-i)*W.natDegree < i*m + (d-i)*m :=
        Nat.add_lt_add_left (Nat.mul_lt_mul_of_pos_left hw (Nat.sub_pos_of_lt lt)) _
      _ = d*m := by rw [← Nat.add_mul, Nat.add_sub_of_le lt.le]
  have init : PolynomialTop
      (∑ i ∈ range d, C (P.coeff i) * U^i * W^(d-i)) (d*m) 0 := by
    constructor
    · exact natDegree_sum_le_of_forall_le _ _ fun i hi => (lowTerm i hi).le
    rw [finsetSum_coeff]
    exact sum_eq_zero fun i hi => coeff_eq_zero_of_natDegree_lt (lowTerm i hi)
  simpa using init.add (((constant (P.coeff d)).mul (h.pow d)).reindex (Nat.zero_add _))

#print axioms homogeneous

end LeanProofs.IPRA.Algebra.PolynomialTop
