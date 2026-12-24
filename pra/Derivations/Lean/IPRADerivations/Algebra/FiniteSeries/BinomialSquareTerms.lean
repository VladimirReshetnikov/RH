import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-! # The first five terms after the initial value of a binomial square recurrence

Each row determines the next term by subtraction. The formulas therefore
hold over arbitrary commutative rings, including in positive characteristic. -/

set_option autoImplicit false
set_option maxHeartbeats 650000

namespace LeanProofs.IPRA.Algebra.FiniteSeries.BinomialSquare

variable {R : Type*} [CommRing R]

def D (q : ℕ → R) := q 0 - (q 0)^2
def J (q : ℕ → R) := 2 * q 0 - 1

theorem J_sq (q : ℕ → R) : (J q)^2 = 1 - 4 * D q := by
  unfold J D
  ring

variable {q : ℕ → R}
variable (h : ∀ m : ℕ, ∑ j ∈ Finset.range (m+1), (m.choose j : R) * (q j * q (m-j)) =
  q (m+1) + q m)
include h

private theorem next_term (m : ℕ) :
    q (m+1) = (∑ j ∈ Finset.range (m+1), (m.choose j : R) * (q j * q (m-j))) - q m :=
  eq_sub_of_add_eq (h m).symm

theorem q_one : q 1 = -D q := by
  refine (next_term h 0).trans ?_
  norm_num [Finset.sum_range_succ, Nat.choose, D]
  ring

theorem q_two : q 2 = -(J q * D q) := by
  refine (next_term h 1).trans ?_
  norm_num [Finset.sum_range_succ, Nat.choose, q_one h, J]
  ring

theorem q_three : q 3 = 6 * (D q)^2 - D q := by
  refine (next_term h 2).trans ?_
  norm_num [Finset.sum_range_succ, Nat.choose, q_one h, q_two h, J, D]
  ring

theorem q_four : q 4 = J q * (12 * (D q)^2 - D q) := by
  refine (next_term h 3).trans ?_
  norm_num [Finset.sum_range_succ, Nat.choose, q_one h, q_two h, q_three h, J, D]
  ring

theorem q_five : q 5 = -120 * (D q)^3 + 30 * (D q)^2 - D q := by
  refine (next_term h 4).trans ?_
  norm_num [Finset.sum_range_succ, Nat.choose, q_one h, q_two h, q_three h, q_four h, J, D]
  ring

#print axioms J_sq
#print axioms q_one
#print axioms q_two
#print axioms q_three
#print axioms q_four
#print axioms q_five

end LeanProofs.IPRA.Algebra.FiniteSeries.BinomialSquare
