import IPRADerivations.AnalyticNumberTheory.GRH.Evaluators.Principal.Bounds.PrincipalWeightedExponentialTail

/-! A linear degree payment for the original weighted Taylor row.
Five powers of the three-quarter contraction pay two dyadic bits. -/

set_option autoImplicit false
set_option maxHeartbeats 120000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.PrincipalWeightedRowBudget

open_ipra
open LeanProofs.IPRA.Analysis
open GaussianRationalMetric (bounded distanceBounded)
open GaussianCoefficientNameBounds (unit bounded_radius_mono_one)
open RetainedExponentialFoldComparison (finiteWeight)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def scale (V : PTm n) : PTm n := succ (quo V (num 3))
def inner (V : PTm n) : PTm n := num 3*scale V
def outer (V : PTm n) : PTm n := num 4*scale V
ipra_subst scale [PTm.subst_num]
ipra_subst outer [PTm.subst_num]

theorem inner_ge (V : PTm n) : Γ ⊢[PRAAx] le V (inner V) :=
  le_of_lt (Division.lt_mul_succ_quo (.eqRefl (num 3 : PTm n)))

theorem outer_ge_inner (V : PTm n) : Γ ⊢[PRAAx] le (inner V) (outer V) := by
  ipra_le! using [inner, outer]

theorem outer_positive (V : PTm n) : Γ ⊢[PRAAx] le one (outer V) := by
  ipra_pos using [outer, scale]

private theorem block_bound (V : PTm n) :
    Γ ⊢[PRAAx] le (num 4*pw (inner V) (num 5)) (pw (outer V) (num 5)) := by
  have left : Γ ⊢[PRAAx] num 4 * pw (inner V) (num 5) ≐ num 972 * pw (scale V) (num 5) := by
    unfold inner
    ipra_pow_eq
  have right : Γ ⊢[PRAAx] pw (outer V) (num 5) ≐ num 1024 * pw (scale V) (num 5) := by
    unfold outer
    ipra_pow_eq
  ipra_le! with [left, right]

/-- Blocks of five weighted terms pay two exact dyadic bits each. -/
theorem contraction_budget (V M : PTm n) :
    Γ ⊢[PRAAx] le (pw (inner V) M*unit (two*quo M (num 5))) (pw (outer V) M) := by
  let m := quo M (num 5)
  let r := rem M (num 5)
  have hM : Γ ⊢[PRAAx] M ≐ num 5 * m + r := (div_mod_at (.eqRefl (num 5))).andE₁
  have factor (a : PTm n) : Γ ⊢[PRAAx] pw a M ≐ pw (pw a (num 5)) m * pw a r := by
    ipra_rw [hM]
    ipra_pow_eq
  have left : Γ ⊢[PRAAx] pw (inner V) M * unit (two * m) ≐ pw (num 4 * pw (inner V) (num 5)) m * pw (inner V) r := by
    ipra_rw [factor (inner V)]
    ipra_pow_eq
  exact le_congr left.eqSymm (factor (outer V)).eqSymm
    (Common.mul_le_mul (pw_le_pw m (block_bound V)) (pw_le_pw r (outer_ge_inner V)))

/-- A dyadic bound on the actual index pays the enlarged exponential
argument, and the remaining degree pays the required row precision. -/
theorem linear_payment (N A V M B s : PTm n)
    (hAR : Γ ⊢[PRAAx] le A (outer V)) (hN : Γ ⊢[PRAAx] le N (unit B))
    (h : Γ ⊢[PRAAx] le (s+B*monus (outer V) A) (two*quo M (num 5))) :
    Γ ⊢[PRAAx] le ((pw (inner V) M*pw N (outer V))*unit s) (pw N A*pw (outer V) M) := by
  let v := inner V
  let R := outer V
  let E := monus R A
  have first : Γ ⊢[PRAAx] le (pw N E * unit s) (unit (two * quo M (num 5))) :=
    le_trans (le_congr (.eqRefl _) (by ipra_pow_eq) (mul_le_mul_right (unit s) (pw_le_pw E hN)))
      (GaussianExponentialReference.unit_monotone h)
  have left : Γ ⊢[PRAAx] (pw N A * pw v M) * (pw N E * unit s) ≐ (pw v M * pw N R) * unit s := by
    ipra_rw [eq_add_of_le hAR]
    ipra_pow_eq
  ipra_le! with [left, mul_le_mul_left (pw N A * pw v M) first, mul_le_mul_left (pw N A) (contraction_budget V M)]

theorem original_weighted_row_tail (p A V d L z N B s : PTm n)
    (hN : Γ ⊢[PRAAx] le one N) (hAR : Γ ⊢[PRAAx] le A (outer V))
    (hz : Γ ⊢[PRAAx] bounded z V one) (hNB : Γ ⊢[PRAAx] le N (unit B))
    (h : Γ ⊢[PRAAx] le (s+B*monus (outer V) A) (two*quo (succ d) (num 5))) :
    Γ ⊢[PRAAx] distanceBounded (finiteWeight A p (d+L) z N) (finiteWeight A p d z N) one (unit s) :=
  PrincipalWeightedExponentialTail.finite_weight_paid p A (inner V) (outer V) d L z N s hN
    (outer_positive V) (outer_ge_inner V) (bounded_radius_mono_one (inner_ge V) hz)
    (linear_payment N A V (succ d) B s hAR hNB h)

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.PrincipalWeightedRowBudget
