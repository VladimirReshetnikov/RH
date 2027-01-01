import IPRADerivations.Core.Chain
import IPRADerivations.Combinatorics.HookProduct

/-! # Counting boxes from a row profile

If `f(i)` is the gap between consecutive widths `g(i)` and `g(i+1)`,
the first `N` rows contain all columns of heights at most `N`, plus
a rectangle of height `N` and width `g(N)` from the taller columns. -/

set_option autoImplicit false

namespace LeanProofs.IPRA.Combinatorics.HookProduct

open_ipra

variable {n : ℕ} {Γ : List (Fm PTm n)} (f g : PTm 2) {N x y : PTm n}

private theorem row_step (i x y : PTm n)
    (ih : Γ ⊢[PRAAx] ap2 (sumF g) i y ≐ boxes f i x + i * inst2 g i y)
    (gap : Γ ⊢[PRAAx] inst2 g i y ≐ inst2 g (succ i) y + inst2 f i x) :
    Γ ⊢[PRAAx] ap2 (sumF g) (succ i) y ≐ boxes f (succ i) x + succ i * inst2 g (succ i) y := by
  unfold boxes
  refine ipra_chain [sum_succ' _ _ _,congrAdd ih gap,?_,← congrAdd (sum_succ' _ _ _) (.eqRefl _)]
  rw [size_at]
  unfold boxes
  ipra_rw [gap]
  ipra_ring

theorem rows_prefix
    (gaps : Γ ⊢[PRAAx] Fm.all (lt (var 0) (Syn.shift N) ⟶
      inst2 g (var 0) (Syn.shift y) ≐
        inst2 g (succ (var 0)) (Syn.shift y) + inst2 f (var 0) (Syn.shift x))) :
    Γ ⊢[PRAAx] ap2 (sumF g) N y ≐ boxes f N x + N * inst2 g N y := by
  ipra_qfind_upto N with
    (ap2 (sumF g) (var 0) (Syn.shift y) ≐ boxes f (var 0) (Syn.shift x) +
      var 0 * inst2 g (var 0) (Syn.shift y)) [subst_boxes,subst_inst2]
  · unfold boxes
    ipra_rw* [sum_zero,zero_mul,add_zero]
  · ipra_step [ih,hi]
    exact row_step f g _ _ _ ih (.impE (by simpa [Syn.shift] using gaps.allOpen.wk2) hi)

theorem rows_eq_boxes
    (gaps : Γ ⊢[PRAAx] Fm.all (lt (var 0) (Syn.shift N) ⟶
      inst2 g (var 0) (Syn.shift y) ≐
        inst2 g (succ (var 0)) (Syn.shift y) + inst2 f (var 0) (Syn.shift x)))
    (last : Γ ⊢[PRAAx] inst2 g N y ≐ zero) :
    Γ ⊢[PRAAx] ap2 (sumF g) N y ≐ boxes f N x :=
  ipra_chain [rows_prefix f g gaps,congrAdd (.eqRefl _) (mul_eq_zero_of_right last),add_zero _]

#print axioms row_step
#print axioms rows_prefix
#print axioms rows_eq_boxes

end LeanProofs.IPRA.Combinatorics.HookProduct
