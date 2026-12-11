import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TwistDyadicIntervalBound
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TwistMomentLogBudget
import IPRADerivations.Core.Search

/-!
# Exponent-cleared character prefix bound

A bounded binary-length search and the integer square root determine the
dyadic scale and the rectangle budget. Raising the resulting prefix
bound to the power `2d` pays the logarithm with one factor of the modulus.
-/

set_option autoImplicit false

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TwistCharacterPowerBound

open_ipra
open AbsDiff (absd)
open DyadicCharacterIntervals (windowAbs)

variable {n : ℕ} {Γ : List (Fm PTm n)}

private abbrev lengthBody : PTm 2 := monus (var 1) (pw two (var 0))

private theorem length_body_at (i m : PTm n) : inst2 lengthBody i m = monus m (pw two i) := by
  simp [inst2]

private abbrev binaryLength (m : PTm n) : PTm n := Search.mu lengthBody (succ m) m

/-- The bounded exponent whose power of two is within a factor of two of the modulus. -/
abbrev dyadicExponent (m : PTm n) : PTm n := pred (binaryLength m)

/-- The bounded binary search gives both dyadic guards for every positive modulus. -/
theorem dyadic_guards (m : PTm n) (hm : Γ ⊢[PRAAx] m ≐ succ (pred m)) :
    Γ ⊢[PRAAx] le (pw two (dyadicExponent m)) m ⋏ le m (two*pw two (dyadicExponent m)) := by
  have candidate : Γ ⊢[PRAAx] inst2 lengthBody m m ≐ zero := by
    rw [length_body_at]
    exact le_trans (le_succ_self m) (Analysis.RationalClosure.succ_le_two_pow m)
  have found := Search.search_found (f := lengthBody) (N := succ m) candidate (le_refl (succ m))
  have upper : Γ ⊢[PRAAx] le m (pw two (binaryLength m)) := by
    simpa only [length_body_at, le, binaryLength] using found.andE₂.andE₁
  refine .orE (zero_or_succ (binaryLength m)) ?_ ?_
  · ipra_branch h with [upper, hm]
    dsimp only [dyadicExponent]
    ipra_rw [h, pred_zero, pw_zero two]
    ipra_rw [h, pw_zero two] at upper
    exact .andI (Common.one_le_of_pos hm) (le_trans upper (by ipra_le 1))
  · ipra_branch h with [upper]
    ipra_rw [h, pw_succ two _] at upper
    refine .andI ?_ (le_congr (.eqRefl _) (mul_comm _ _) upper)
    refine .orE (lt_or_le (pw two (dyadicExponent m)) m) (le_of_lt Prf.hyp0) ?_
    ipra_branch impossible with [h]
    have below : _ ⊢[PRAAx] lt (dyadicExponent m) (binaryLength m) :=
      lt_congr (.eqRefl _) h.eqSymm (le_refl (succ (dyadicExponent m)))
    have excluded := Search.search_minimal (f := lengthBody) below
    rw [length_body_at] at excluded
    exact .botE _ (excluded.impE impossible)

/-- The square of one plus the integer square root is at most four times a positive modulus. -/
theorem upper_root_square (m : PTm n) (hm : Γ ⊢[PRAAx] le one m) :
    Γ ⊢[PRAAx] le ((isqrt m+one)*(isqrt m+one)) ((two*two)*m) := by
  have root : Γ ⊢[PRAAx] le one (isqrt m) := Isqrt.le_of_sq_le (by ipra_rw [one_mul one]; exact hm)
  have double : Γ ⊢[PRAAx] le (isqrt m+one) (two*isqrt m) := by ipra_le! with [root]
  have square := sq_le_sq double
  ipra_le! with [square, isqrt_le m]

private theorem power_twice (a d : PTm n) :
    Γ ⊢[PRAAx] pw a (two*d) ≐ pw (a*a) d := by
  ipra_rw [← pw_pow a two d, pw_succ a one, pw_one a]

/-- An interval bound `(j+2)B` with a dyadic scale and `B² ≤ 4m`
implies the moment's bound with all powers integral. -/
theorem clear_exponent (A j B m d : PTm n)
    (hA : Γ ⊢[PRAAx] le A ((j+two)*B))
    (hR : Γ ⊢[PRAAx] le (pw two j) m)
    (hB : Γ ⊢[PRAAx] le (B*B) ((two*two)*m))
    (hd : Γ ⊢[PRAAx] le one d) :
    Γ ⊢[PRAAx] le (pw A (two*d)) (pw (two*succ (two*d)) (two*d)*pw m (succ d)) := by
  have expPos : Γ ⊢[PRAAx] le one (two*d) := by ipra_le! with [hd]
  have doubleSucc : Γ ⊢[PRAAx] succ (succ j) ≐ j+two := by ipra_ring
  have logBound := TwistMomentLogBudget.log_power_of_dyadic_lower m j (two*d) expPos hR
  ipra_rw [doubleSucc] at logBound
  have rootBound := pw_le_pw d hB
  ipra_rw [← power_twice B d, pw_mul_bases (two*two) m d] at rootBound
  have bound := pw_le_pw (two*d) hA
  ipra_rw [pw_mul_bases (j+two) B (two*d)] at bound
  have combined := le_trans bound (Common.mul_le_mul logBound rootBound)
  ipra_rw [pw_mul_bases two (succ (two*d)) (two*d), power_twice two d, pw_succ m d]
  ipra_le! with [combined]

/-- This proves the power-cleared periodic prefix estimate once the row energy is available. -/
theorem prefix_power_of_energy (f g : PTm 2) (N m x d : PTm n)
    (hm : Γ ⊢[PRAAx] le one m) (hd : Γ ⊢[PRAAx] le one d)
    (mean : Γ ⊢[PRAAx] ap2 (sumF f) m x ≐ ap2 (sumF g) m x)
    (energy : Γ ⊢[PRAAx] TwistDyadicIntervalBound.energyBudget
      (perB f) (perB g) m (pairT m x)) :
    let A := absd (ap2 (sumF (perB f)) N (pairT m x)) (ap2 (sumF (perB g)) N (pairT m x))
    Γ ⊢[PRAAx] le (pw A (two*d)) (pw (two*succ (two*d)) (two*d)*pw m (succ d)) := by
  have pos := Common.pos_of_one_le hm
  have scale := dyadic_guards m pos
  have bound := TwistDyadicIntervalBound.prefix_bound_of_energy f g N m x
    (isqrt m+one) (dyadicExponent m) pos mean energy scale.andE₁ scale.andE₂
    (le_of_lt (lt_isqrt_succ_sq m))
  exact clear_exponent _ (dyadicExponent m) (isqrt m+one) m d bound scale.andE₁
    (upper_root_square m hm) hd

/-- The power-cleared bound also holds for a window of arbitrary length and start. -/
theorem window_power_of_energy (f g : PTm 2) (s N m x d : PTm n)
    (hm : Γ ⊢[PRAAx] le one m) (hd : Γ ⊢[PRAAx] le one d)
    (mean : Γ ⊢[PRAAx] ap2 (sumF f) m x ≐ ap2 (sumF g) m x)
    (energy : Γ ⊢[PRAAx] TwistDyadicIntervalBound.energyBudget
      (perB f) (perB g) m (pairT m x)) :
    let A := windowAbs (perB f) (perB g) s N (pairT m x)
    Γ ⊢[PRAAx] le (pw A (two*d)) (pw (two*succ (two*d)) (two*d)*pw m (succ d)) := by
  have pos := Common.pos_of_one_le hm
  have scale := dyadic_guards m pos
  have small := le_of_lt (Multiplicative.rem_lt' pos N)
  have bound := TwistDyadicIntervalBound.window_bound_of_energy (perB f) (perB g)
    s (rem N m) m (pairT m x) (isqrt m+one) (dyadicExponent m) energy scale.andE₁ scale.andE₂ small
    (le_of_lt (lt_isqrt_succ_sq m))
  have reduction := DyadicCharacterPrefix.window_reduce f g s N m x pos mean
  exact clear_exponent _ (dyadicExponent m) (isqrt m+one) m d
    (le_congr reduction.eqSymm (.eqRefl _) bound) scale.andE₁ (upper_root_square m hm) hd

/-- An outer factor of `b` in the natural bound is absorbed by the original modulus `m=d·b²`. -/
theorem clear_square_factor (A j B d b m k : PTm n)
    (bound : Γ ⊢[PRAAx] le A ((j+two)*(b*B)))
    (scale : Γ ⊢[PRAAx] le (pw two j) d)
    (root : Γ ⊢[PRAAx] le (B*B) ((two*two)*d))
    (factor : Γ ⊢[PRAAx] m ≐ d*(b*b))
    (hb : Γ ⊢[PRAAx] le one b) (hk : Γ ⊢[PRAAx] le one k) :
    Γ ⊢[PRAAx] le (pw A (two*k)) (pw (two*succ (two*k)) (two*k)*pw m (succ k)) := by
  have square := le_congr (one_mul one) (.eqRefl _) (Common.mul_le_mul hb hb)
  have small : Γ ⊢[PRAAx] le d m :=
    le_congr (Common.mul_one_right d) factor.eqSymm (mul_le_mul_left d square)
  have scaled : Γ ⊢[PRAAx] le ((b*B)*(b*B)) ((two*two)*m) := by
    have pay := mul_le_mul_left (b*b) root
    ipra_le sl pay with -4 * natEq factor
  exact clear_exponent A j (b*B) m k bound (le_trans scale small) scaled hk

#print axioms clear_exponent
#print axioms clear_square_factor
#print axioms prefix_power_of_energy
#print axioms window_power_of_energy

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TwistCharacterPowerBound
