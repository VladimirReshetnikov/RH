import IPRADerivations.Analysis.RationalArithmetic.Powers.PowerSums
import IPRADerivations.Core.BinderTactics
import IPRADerivations.Core.OrderTactics
import IPRADerivations.Core.SumTactics

/-! A finite bound on inverse-square-root weights at the positive right
endpoints of a uniform prefix. Integer square-root increments supply
row majorants whose sum telescopes on the exact mesh. -/

set_option autoImplicit false

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TwistThetaSquareRootMesh

open_ipra

variable {n : ℕ} {Γ : List (Fm PTm n)}

def root (R i : PTm n) : PTm n := isqrt (R*R*i)
def increment (R i : PTm n) : PTm n := monus (root R (succ i)+one) (root R i)

ipra_subst root [isqrt]
ipra_subst increment [subst_root]

private def rootBody : PTm 2 := root (var 1) (var 0)
def incrementBody : PTm 2 := increment (var 1) (var 0)

private theorem root_at (i R : PTm n) : inst2 rootBody i R = root R i := by
  simp only [rootBody, inst2, subst_root, Syn.subst_var, Matrix.cons_val_zero, Matrix.cons_val_one]

theorem increment_at (i R : PTm n) : inst2 incrementBody i R = increment R i := by
  simp only [incrementBody, inst2, subst_increment, Syn.subst_var, Matrix.cons_val_zero, Matrix.cons_val_one]

private theorem root_monotone (R : PTm n) {i j : PTm n} (h : Γ ⊢[PRAAx] le i j) :
    Γ ⊢[PRAAx] le (root R i) (root R j) :=
  Isqrt.le_of_sq_le (le_trans (isqrt_le (R*R*i)) (mul_le_mul_left (R*R) h))

private theorem increment_add (R i : PTm n) :
    Γ ⊢[PRAAx] root R i+increment R i ≐ root R (succ i)+one :=
  (eq_add_of_le (le_trans (root_monotone R (le_succ_self i)) (le_add_right _ _))).eqSymm

/-- One increment after rounding up majorizes the inverse square root
at its own right endpoint, in cleared natural form. -/
theorem increment_square_lower (R i : PTm n) (hR : Γ ⊢[PRAAx] le one R) :
    Γ ⊢[PRAAx] le (R*R) ((num 4*increment R i)*(num 4*increment R i)*succ i) := by
  let b := succ i
  let x := root R b
  let y := root R i
  let d := increment R i
  let u := x+one
  have hu : Γ ⊢[PRAAx] y+d ≐ u := increment_add R i
  have yx : Γ ⊢[PRAAx] le y x := root_monotone R (le_succ_self i)
  have argPositive : Γ ⊢[PRAAx] le one (R*R*b) := by ipra_pos with [hR] using [b]
  have xPositive : Γ ⊢[PRAAx] le one x := Isqrt.le_of_sq_le
    (le_congr (one_mul one).eqSymm (.eqRefl _) argPositive)
  have diff : Γ ⊢[PRAAx] y*y+d*(u+y) ≐ u*u := by
    exact (congrAdd (.eqRefl _) (congrMul (.eqRefl d) (congrAdd hu.eqSymm (.eqRefl y)))).eqTrans
      ((by ipra_ring : Γ ⊢[PRAAx] y*y+d*((y+d)+y) ≐ (y+d)*(y+d)).eqTrans (congrMul hu hu))
  have first : Γ ⊢[PRAAx] le (R*R+y*y) (u*u) :=
    le_trans (le_congr (.eqRefl _) (by unfold b; ipra_ring)
      (add_le_add_left (R*R) (isqrt_le (R*R*i)))) (le_of_lt (lt_isqrt_succ_sq (R*R*b)))
  have gap : Γ ⊢[PRAAx] le (R*R) (d*(u+y)) :=
    le_of_add_le_add_right (le_congr (.eqRefl _) ((add_comm _ _).eqTrans diff).eqSymm first)
  have twice : Γ ⊢[PRAAx] le (u+y) (two*u) := by
    ipra_le! with [yx] using [u]
  have cap : Γ ⊢[PRAAx] le u (two*x) := by ipra_le! with [xPositive] using [u]
  have span : Γ ⊢[PRAAx] le (d*(u+y)) ((num 4*d)*x) :=
    le_trans (mul_le_mul_left d twice)
      (le_congr (by ipra_ring) (by ipra_ring) (mul_le_mul_left (two*d) cap))
  have squared := sq_le_sq (le_trans gap span)
  have result : Γ ⊢[PRAAx] le ((R*R)*(R*R)) ((R*R)*((num 4*d)*(num 4*d)*b)) :=
    le_trans squared (le_congr (by ipra_ring) (by ipra_ring)
      (mul_le_mul_left ((num 4*d)*(num 4*d)) (show Γ ⊢[PRAAx] le (x*x) (R*R*b) from isqrt_le _)))
  exact Common.mul_cancel_le (by ipra_pos with [hR]) result

/-- The whole rounded increment sum is the endpoint root plus the
number of observation units. -/
theorem increment_sum (N R : PTm n) :
    Γ ⊢[PRAAx] ap2 (sumF incrementBody) N R ≐ root R N+N := by
  let low := rootBody
  let total := ap2 (sumF low) N R
  have row : Γ ⊢[PRAAx] Fm.all (lt (var 0) (Syn.shift N) ⟶
    inst2 (addBody low incrementBody) (var 0) (Syn.shift R) ≐
      inst2 (addBody (shiftBody low) one) (var 0) (Syn.shift R)) := by
    ipra_enter [_hi]
    simpa only [Syn.shift, low, inst2_addBody, inst2_shiftBody, root_at, increment_at,
      LeanProofs.IPRA.SumTactics.inst2_one] using
      (increment_add (Syn.shift R) (var 0))
  have sumRows := sum_congr_bounded (addBody low incrementBody) (addBody (shiftBody low) one) R R N row
  have read := (sum_add low incrementBody N R).eqSymm.eqTrans
    (sumRows.eqTrans (sum_add (shiftBody low) one N R))
  have ones : Γ ⊢[PRAAx] ap2 (sumF (one : PTm 2)) N R ≐ N := by
    have cnt := sum_congr_bounded (Γ := Γ) (one : PTm 2) (var 1) R one N (by
      ipra_enter [_hi]
      rw [LeanProofs.IPRA.SumTactics.inst2_one, LeanProofs.IPRA.SumTactics.inst2_var1]
      exact .eqRefl (one : PTm (n+1)))
    exact cnt.eqTrans ((sum_const_param N one).eqTrans (Common.mul_one_right N))
  have telescope := LeanProofs.IPRA.Analysis.PowerSums.telescope' (Γ := Γ) low N R
  have initial : Γ ⊢[PRAAx] root R zero ≐ zero :=
    (congrAp1 isqrtF (mul_zero (R*R))).eqTrans isqrt_zero
  have shifted : Γ ⊢[PRAAx] ap2 (sumF (shiftBody low)) N R ≐ total+root R N := by
    simp only [low, root_at] at telescope
    exact ((add_zero _).eqSymm.eqTrans (congrAdd (.eqRefl _) initial.eqSymm)).eqTrans telescope
  have merged : Γ ⊢[PRAAx] total+ap2 (sumF incrementBody) N R ≐ total+(root R N+N) :=
    read.eqTrans ((congrAdd shifted ones).eqTrans (by ipra_ring))
  exact add_left_cancel merged

def scale (N : PTm n) : PTm n := isqrt N+one
ipra_subst scale [isqrt]

/-- The endpoint `i+1` has a natural majorant `4·increment` for the
square root of `N/(i+1)`, with total increment sum at most `5N`. -/
theorem increment_budget (N : PTm n) (hN : Γ ⊢[PRAAx] le one N) :
    let R := scale N
    Γ ⊢[PRAAx] le N (R*R) ⋏ le (ap2 (sumF incrementBody) N R) (num 5*N) := by
  intro R
  let r := isqrt N
  have hr : Γ ⊢[PRAAx] le one r :=
    Isqrt.le_of_sq_le (le_congr (one_mul one).eqSymm (.eqRefl _) hN)
  have lower : Γ ⊢[PRAAx] le N (R*R) := le_of_lt (lt_isqrt_succ_sq N)
  have bigger : Γ ⊢[PRAAx] le R (two*r) := by ipra_le! with [hr] using [R, scale]
  have upper : Γ ⊢[PRAAx] le (R*R) (num 4*N) :=
    le_trans (sq_le_sq bigger) (le_congr (by ipra_ring) (.eqRefl _) (mul_le_mul_left (num 4) (isqrt_le N)))
  have endpoint : Γ ⊢[PRAAx] le (root R N) (R*R) :=
    Common.le_of_sq_le (le_trans (isqrt_le (R*R*N)) (mul_le_mul_left (R*R) lower))
  have total : Γ ⊢[PRAAx] le (root R N+N) (num 5*N) := by ipra_le! with [endpoint, upper]
  exact .andI lower (le_congr (increment_sum N R).eqSymm (.eqRefl _) total)

#print axioms increment_square_lower
#print axioms increment_sum
#print axioms increment_budget

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TwistThetaSquareRootMesh
