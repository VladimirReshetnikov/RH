import IPRADerivations.Core.FixedSumTactics

/-! # Fixed parameters in bounded sums with the same final count -/

set_option autoImplicit false

namespace LeanProofs.IPRA.Checks.FixedSumTacticsTests

open_ipra
open LeanProofs.ConciseIPRA

variable {n : ℕ} {Γ : List (Fm PTm n)}

private example (f g : PTm 2) (N _M : PTm n)
    (h : Γ ⊢[PRAAx] Fm.all (lt (var 0) (Syn.shift N) ⟶
      inst2 f (var 0) (Syn.shift N) ≐ inst2 g (var 0) (Syn.shift N))) :
    Γ ⊢[PRAAx] ap2 (sumF f) N N ≐ ap2 (sumF g) N N := by
  fail_if_success ipra_sum_lin_fixed on _M [hi]
  ipra_sum_lin_fixed on N [hi]
  exact h.allOpen.wk.impE hi

private example (f g : PTm 3) (N y : PTm n)
    (h : Γ ⊢[PRAAx] Fm.all (lt (var 0) (Syn.shift N) ⟶
      le (inst3 f (var 0) (Syn.shift N) (Syn.shift y))
        (inst3 g (var 0) (Syn.shift N) (Syn.shift y)))) :
    Γ ⊢[PRAAx] le (ap3 (sum2F f) N N y) (ap3 (sum2F g) N N y) := by
  ipra_sum_lin_fixed on N [hi] with [h]
  ipra_elims h at [var 0] with [hi]

private example (f g : PTm 2) (N x : PTm n)
    (h : Γ ⊢[PRAAx] Fm.all (lt (var 0) (Syn.shift N) ⟶
      le (inst2 f (var 0) (pairT (Syn.shift N) (Syn.shift x)))
        (inst2 g (var 0) (pairT (Syn.shift N) (Syn.shift x))))) :
    Γ ⊢[PRAAx] le (ap2 (sumF f) N (pairT N x)) (ap2 (sumF g) N (pairT N x)) := by
  ipra_sum_lin_fixed on N [hi] using [shift_pairT]
  exact h.allOpen.wk.impE hi

end LeanProofs.IPRA.Checks.FixedSumTacticsTests
