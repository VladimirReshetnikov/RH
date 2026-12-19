import IPRADerivations.Core.SumOrder

/-! # Comparing scaled sums

Each side can read its own parameter. The scales may vanish, so the
comparison also applies when clearing denominators before summing.
-/

set_option autoImplicit false

namespace LeanProofs.IPRA

open LeanProofs.ConciseIPRA
open ConciseIPRA.PTm (zero)
open Syn
open scoped Fm

variable {n : ℕ} {Γ : List (Fm PTm n)}

/-- Sum a pointwise comparison `a * f(i, x) ≤ b * g(i, y)` for `i < N`. -/
theorem sum_scaled_le_scaled (f g : PTm 2) (a b N x y : PTm n)
    (h : Γ ⊢[PRAAx] Fm.all (lt (var 0) (Syn.shift N) ⟶
      le (Syn.shift a * inst2 f (var 0) (Syn.shift x))
        (Syn.shift b * inst2 g (var 0) (Syn.shift y)))) :
    Γ ⊢[PRAAx] le (a * ap2 (sumF f) N x) (b * ap2 (sumF g) N y) := by
  refine le_congr (.eqRefl _) ((congrAdd (.eqRefl _) (zero_mul _)).eqTrans (add_zero _))
    (sum_scaled_le_weighted_pair f g g a b zero x y y N (.allI (.impI ?_)))
  rw [show Syn.shift (zero : PTm n) = zero by simp [Syn.shift]]
  exact le_congr (.eqRefl _) ((congrAdd (.eqRefl _) (zero_mul _)).eqTrans (add_zero _)).eqSymm
    (.impE h.allOpen.wk Prf.hyp0)

/-- Put the scale only on the upper bound. -/
theorem sum_le_scaled_sum (f g : PTm 2) (b N x y : PTm n)
    (h : Γ ⊢[PRAAx] Fm.all (lt (var 0) (Syn.shift N) ⟶
      le (inst2 f (var 0) (Syn.shift x)) (Syn.shift b * inst2 g (var 0) (Syn.shift y)))) :
    Γ ⊢[PRAAx] le (ap2 (sumF f) N x) (b * ap2 (sumF g) N y) := by
  refine le_congr (one_mul _) (.eqRefl _)
    (sum_scaled_le_scaled f g one b N x y (.allI (.impI ?_)))
  rw [show Syn.shift (one : PTm n) = one by simp [Syn.shift]]
  exact le_congr (one_mul _).eqSymm (.eqRefl _) (.impE h.allOpen.wk Prf.hyp0)

/-- A uniform bound `a * f(i, x) ≤ L` gives `a * ∑ f ≤ N * L`. -/
theorem sum_scaled_le_uniform_bound (f : PTm 2) (a N x L : PTm n)
    (h : Γ ⊢[PRAAx] Fm.all (lt (var 0) (Syn.shift N) ⟶
      le (Syn.shift a * inst2 f (var 0) (Syn.shift x)) (Syn.shift L))) :
    Γ ⊢[PRAAx] le (a * ap2 (sumF f) N x) (N * L) := by
  refine le_congr (.eqRefl _) ((one_mul _).eqTrans (sum_const_param N L))
    (sum_scaled_le_scaled f (var 1) a one N x L (.allI (.impI ?_)))
  rw [show Syn.shift (one : PTm n) = one by simp [Syn.shift]]
  exact le_congr (.eqRefl _) (one_mul _).eqSymm (.impE h.allOpen.wk Prf.hyp0)

#print axioms sum_scaled_le_scaled
#print axioms sum_le_scaled_sum
#print axioms sum_scaled_le_uniform_bound

end LeanProofs.IPRA
