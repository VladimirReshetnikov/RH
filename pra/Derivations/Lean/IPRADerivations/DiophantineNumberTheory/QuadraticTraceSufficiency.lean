import IPRADerivations.DiophantineNumberTheory.QuadraticTraceCongruence

/-! # Sufficient conditions for the two column tests

If A = 2f + g and B = g, a split f = (r−1)g + PU makes
A − (2r−1)B a multiple of 2P. A dual vector for g then
supplies the multiple of P required by the second test. -/

set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option maxRecDepth 27700

namespace LeanProofs.IPRA.DiophantineNumberTheory.QuadraticTracePairing.Columns

open_ipra

variable {n : ℕ} {Γ : List (Fm PTm n)}

private theorem delta_row (P r : PTm n) {D A B f g U : ZT n}
    (he : Γ ⊢[PRAAx] ZT.eq D (A - (ZT.ofNat (two*r) - ZT.ofNat one)*B))
    (ha : Γ ⊢[PRAAx] ZT.eq A (ZT.ofNat two*f + ZT.ofNat one*g))
    (hb : Γ ⊢[PRAAx] ZT.eq B g)
    (hs : Γ ⊢[PRAAx] ZT.eq f ((ZT.ofNat r - ZT.ofNat one)*g + ZT.ofNat P*U)) :
    Γ ⊢[PRAAx] ZT.eq D (ZT.ofNat (two*P)*U) := by
  ipra_zlc he + ha - (𝔞 (two*r) - 1) * hb + 2 * hs

theorem delta_multiple (A B f g U : ZB) (N P r x y : PTm n)
    (ha : Γ ⊢[PRAAx] ZB.combination A f g N x y y (ZT.ofNat two) (ZT.ofNat one))
    (hb : Γ ⊢[PRAAx] ZB.sameOn B g N x y)
    (hs : Γ ⊢[PRAAx] split f g U N P r y) :
    Γ ⊢[PRAAx] ZB.multiple (delta A B) U N (data N P r x) y (ZT.ofNat (two*P)) := by
  unfold ZB.multiple
  ipra_enter [_hi] using [subst_data,ZT.subst_ofNat,InductTactics.subst_two]
  ipra_scope i _ _ shifting [N,P,r,x,y]
  refine delta_row P' r' (f := f.val i y') (delta_at A B N' P' r' x' i) ?_ hb.allImpOpen ?_
  · simpa only [ZT.subst_ofNat,two,one,PTm.subst_succ,PTm.subst_zero,Syn.shift] using! ha.allImpOpen
  · simpa only [ZT.subst_sub,ZT.subst_ofNat,one,PTm.subst_succ,PTm.subst_zero,Syn.shift]
      using! hs.allImpOpen

theorem check_of_split (R A B f g U V : ZB) (N P r x y : PTm n)
    (hp : Γ ⊢[PRAAx] le one P)
    (ha : Γ ⊢[PRAAx] ZB.combination A f g N x y y (ZT.ofNat two) (ZT.ofNat one))
    (hb : Γ ⊢[PRAAx] ZB.sameOn B g N x y)
    (hs : Γ ⊢[PRAAx] split f g U N P r y)
    (hd : Γ ⊢[PRAAx] dual R g V N P P y) :
    Γ ⊢[PRAAx] le one (check R A B N P r x) := by
  have e := delta_multiple A B f g U N P r x y ha hb hs
  have bg : Γ ⊢[PRAAx] ZB.sameOn (lift B) g N (data N P r x) y := by
    unfold ZB.sameOn
    ipra_enter [_hi] using [subst_data]
    exact ZT.eq_trans (lift_at B _ _ _ _ _) hb.allImpOpen
  have eq := ZB.action_congr R _ _ N P _ _ bg
  exact Common.one_le_mul _ _
    (ZB.testDiv_of_multiple (Common.one_le_two_mul P hp) e)
    (ZB.testDiv_congr _ _ _ _ _ _ hp (ZB.sameOn_symm eq) (ZB.testDiv_of_multiple hp hd))

#print axioms delta_multiple
#print axioms check_of_split

end LeanProofs.IPRA.DiophantineNumberTheory.QuadraticTracePairing.Columns
