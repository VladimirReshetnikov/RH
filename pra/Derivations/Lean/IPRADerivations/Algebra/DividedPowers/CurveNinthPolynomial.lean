import IPRADerivations.Algebra.DividedPowers.TableBinomialNumeral
import Mathlib.Tactic.IntervalCases

/-! # The ninth derivative of the curve parameter

Use the first-order equations directly, so the calculation holds
over every commutative coefficient ring without dividing by two.
The last row also gives the ninth derivative of 2y + ax. -/

set_option autoImplicit false
set_option maxHeartbeats 2600000
set_option maxRecDepth 7400

namespace LeanProofs.IPRA.Algebra.DividedPowers.TableRing

variable {R : Type*} [CommRing R]

def curveRowStep (a : R) (x y : ℕ → R) (j : ℕ) : Prop :=
  x (j+1) = 2 * y j + a * x j ∧
  y (j+1) = (if j = 0 then 1 else 0) + 3 * leibnizRow x x j - a * y j

theorem curve_rows_unique (a : R) (x y X Y : ℕ → R) (d : ℕ)
    (hx : x 0 = X 0) (hy : y 0 = Y 0)
    (step : ∀ j, j < d → curveRowStep a x y j)
    (other : ∀ j, j < d → curveRowStep a X Y j) :
    ∀ i, i ≤ d → x i = X i ∧ y i = Y i := by
  intro i
  induction i using Nat.strong_induction_on with
  | ind i ih =>
    intro hi
    cases i with
    | zero => exact ⟨hx,hy⟩
    | succ j =>
      have h := ih j (Nat.lt_succ_self _) (by omega)
      have same : leibnizRow x x j = leibnizRow X X j := by
        refine Finset.sum_congr rfl (fun k hk => ?_)
        have l := Finset.mem_range.mp hk
        rw [(ih k l (by omega)).1, (ih (j-k) (by omega) (by omega)).1]
      obtain ⟨xs,ys⟩ := step j hi
      obtain ⟨Xs,Ys⟩ := other j hi
      rw [xs,ys,Xs,Ys,h.1,h.2,same]
      exact ⟨rfl,rfl⟩

private def firstX (a : R) : ℕ → R
  | 2 => 2
  | 4 => 2 * a^2
  | 6 => 2 * a^4 + 144
  | 8 => 2 * a^6 + 864 * a^2
  | _ => 0

private def firstY (a : R) : ℕ → R
  | 1 => 1
  | 2 => -a
  | 3 => a^2
  | 4 => -a^3
  | 5 => a^4 + 72
  | 6 => -a^5 - 72*a
  | 7 => a^6 + 432*a^2
  | 8 => -a^7 - 432*a^3
  | 9 => a^8 + 1944*a^4 + 48384
  | _ => 0

private theorem first_steps (a : R) (j : ℕ) (hj : j < 9) : curveRowStep a (firstX a) (firstY a) j := by
  interval_cases j <;> norm_num [curveRowStep,leibnizRow,Finset.sum_range_succ,Nat.choose,firstX,firstY]
  all_goals first | (apply And.intro <;> ring) | ring

theorem curve_ninth_polynomial (a : R) (x y : ℕ → R)
    (hx : x 0 = 0) (hy : y 0 = 0)
    (step : ∀ j, j < 9 → curveRowStep a x y j) :
    x 9 = 0 ∧ y 9 = a^8 + 1944*a^4 + 48384 :=
  curve_rows_unique a x y (firstX a) (firstY a) 9 hx hy step (first_steps a) 9 le_rfl

#print axioms curve_rows_unique
#print axioms curve_ninth_polynomial

end LeanProofs.IPRA.Algebra.DividedPowers.TableRing
