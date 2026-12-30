import IPRADerivations.DiophantineNumberTheory.QuadraticTraceSupport
import IPRADerivations.Foundations.SignedRowCongruence

/-! # Independence of the signed representatives in the two column tests

Changing the positive and negative parts of each integer can change
the stored column data. The two divisibility tests only depend on the
integer values in the first N entries. -/

set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option maxRecDepth 27700

namespace LeanProofs.IPRA.DiophantineNumberTheory.QuadraticTracePairing.Columns

open_ipra
open LeanProofs.IPRA.OrderTactics (one_le_of_mul_left one_le_of_mul_right)

variable {n : ℕ} {Γ : List (Fm PTm n)}

theorem lift_congr (B B' : ZB) (N P r x y : PTm n)
    (hb : Γ ⊢[PRAAx] ZB.sameOn B B' N x y) :
    Γ ⊢[PRAAx] ZB.sameOn (lift B) (lift B') N (data N P r x) (data N P r y) := by
  unfold ZB.sameOn
  ipra_enter [_hi] using [subst_data]
  apply ZT.derive
  rw [ZT.toZ_eq (lift_at B _ _ _ _ _),ZT.toZ_eq (lift_at B' _ _ _ _ _)]
  exact ZT.toZ_eq hb.allImpOpen

theorem delta_congr (A B A' B' : ZB) (N P r x y : PTm n)
    (ha : Γ ⊢[PRAAx] ZB.sameOn A A' N x y)
    (hb : Γ ⊢[PRAAx] ZB.sameOn B B' N x y) :
    Γ ⊢[PRAAx] ZB.sameOn (delta A B) (delta A' B') N (data N P r x) (data N P r y) := by
  unfold ZB.sameOn
  ipra_enter [_hi] using [subst_data]
  apply ZT.derive
  rw [ZT.toZ_eq (delta_at A B _ _ _ _ _),ZT.toZ_eq (delta_at A' B' _ _ _ _ _)]
  simp only [ZT.toZ_sub,ZT.toZ_mul]
  have ea := ZT.toZ_eq ha.allImpOpen
  have eb := ZT.toZ_eq hb.allImpOpen
  simp only [Syn.shift] at ea eb
  rw [ea,eb]

theorem check_congr (R A B A' B' : ZB) (N P r x y : PTm n)
    (hp : Γ ⊢[PRAAx] le one P)
    (ha : Γ ⊢[PRAAx] ZB.sameOn A A' N x y)
    (hb : Γ ⊢[PRAAx] ZB.sameOn B B' N x y)
    (h : Γ ⊢[PRAAx] le one (check R A B N P r x)) :
    Γ ⊢[PRAAx] le one (check R A' B' N P r y) := by
  have hd := delta_congr A B A' B' N P r x y ha hb
  have hm := ZB.action_congr R _ _ N P _ _ (lift_congr B B' N P r x y hb)
  exact Common.one_le_mul _ _
    (ZB.testDiv_congr _ _ _ _ _ _ (Common.one_le_two_mul _ hp) hd (one_le_of_mul_left h))
    (ZB.testDiv_congr _ _ _ _ _ _ hp hm (one_le_of_mul_right h))

#print axioms lift_congr
#print axioms delta_congr
#print axioms check_congr

end LeanProofs.IPRA.DiophantineNumberTheory.QuadraticTracePairing.Columns
