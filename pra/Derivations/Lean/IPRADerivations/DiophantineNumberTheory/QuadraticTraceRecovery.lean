import IPRADerivations.DiophantineNumberTheory.QuadraticTraceCongruence
import IPRADerivations.Foundations.SignedSumLemmas

/-! # Recovering a prescribed integral pair from equivalent columns

For accepted data A and B, the decoded integral coordinates are determined
by the signed values of A and B. An independent presentation C = 2f + g,
D = g of the same data therefore recovers f and g entry by entry. -/

set_option autoImplicit false
set_option maxHeartbeats 1100000
set_option maxRecDepth 27700

namespace LeanProofs.IPRA.DiophantineNumberTheory.QuadraticTracePairing.Columns

open_ipra

variable {n : ℕ} {Γ : List (Fm PTm n)}

private theorem first_unique {A B C X f g : ZT n}
    (hx : Γ ⊢[PRAAx] ZT.eq A (ZT.ofNat two * X + B))
    (ha : Γ ⊢[PRAAx] ZT.eq A C)
    (hb : Γ ⊢[PRAAx] ZT.eq B g)
    (hc : Γ ⊢[PRAAx] ZT.eq C (ZT.ofNat two * f + ZT.ofNat one * g)) :
    Γ ⊢[PRAAx] ZT.eq X f := by
  refine ZT.cancel_pos Common.two_pos ?_
  ipra_zlc ha + hc - hx - hb

theorem recover_pair (R A B C D f g : ZB) (N P r x y z : PTm n)
    (hp : Γ ⊢[PRAAx] le one P)
    (h : Γ ⊢[PRAAx] le one (check R A B N P r x))
    (ha : Γ ⊢[PRAAx] ZB.sameOn A C N x y)
    (hb : Γ ⊢[PRAAx] ZB.sameOn B D N x y)
    (hc : Γ ⊢[PRAAx] ZB.combination C f g N y z z (ZT.ofNat two) (ZT.ofNat one))
    (hd : Γ ⊢[PRAAx] ZB.sameOn D g N y z) :
    Γ ⊢[PRAAx] ZB.sameOn (a A B) f N (data N P r x) z ⋏
      ZB.sameOn (lift B) g N (data N P r x) z := by
  have bg := ZB.sameOn_trans hb hd
  unfold ZB.sameOn
  refine .andI ?_ ?_
  · ipra_enter [hi] with [h,hp] using [subst_check,subst_data]
    refine first_unique (recover R A B _ _ _ _ _ hp h hi) ha.allImpOpen bg.allImpOpen ?_
    simpa only [ZT.subst_ofNat,two,one,PTm.subst_succ,PTm.subst_zero,Syn.shift] using hc.allImpOpen
  · ipra_enter [_hi] using [subst_data]
    exact ZT.eq_trans (lift_at B _ _ _ _ _) bg.allImpOpen

#print axioms recover_pair

end LeanProofs.IPRA.DiophantineNumberTheory.QuadraticTracePairing.Columns
