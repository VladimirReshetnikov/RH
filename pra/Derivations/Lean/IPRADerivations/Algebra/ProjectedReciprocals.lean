import Mathlib.Tactic.Ring

/-! # Projected reciprocals for a unit and its inverse

The two reciprocals sum to the idempotent acting as their identity.
The argument uses no division and permits zero divisors. -/

set_option autoImplicit false

namespace LeanProofs.IPRA.Algebra.ProjectedReciprocals

variable {A : Type*} [CommRing A] {e r s z w : A}

theorem sum (ee : e * e = e) (er : e * r = r) (es : e * s = s)
    (unit : z * w = 1) (hr : r = e + z * r) (hs : s = e + w * s) :
    r + s = e := by
  have h : (r - e) * (s - e) = r * s := by
    rw [show r - e = z * r from sub_eq_of_eq_add (hr.trans (add_comm ..)),
      show s - e = w * s from sub_eq_of_eq_add (hs.trans (add_comm ..)), mul_mul_mul_comm, unit, one_mul]
  rw [sub_mul, mul_sub, mul_sub, mul_comm r e, er, es, ee] at h
  refine add_right_cancel (show r + s + (r * s - r - s) = e + (r * s - r - s) from ?_)
  calc
    r + s + (r * s - r - s) = r * s := by ring
    _ = e + (r * s - r - s) := h.symm.trans (by ring)

theorem square (ee : e * e = e) (h : r + s = e) :
    (r - s)^2 = e - 4 * (r * s) := by
  calc
    _ = (r + s) * (r + s) - 4 * (r * s) := by ring
    _ = _ := by rw [h,ee]

#print axioms sum
#print axioms square

end LeanProofs.IPRA.Algebra.ProjectedReciprocals
