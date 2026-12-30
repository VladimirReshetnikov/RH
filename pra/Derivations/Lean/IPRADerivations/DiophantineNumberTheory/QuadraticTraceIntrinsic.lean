import IPRADerivations.DiophantineNumberTheory.QuadraticTraceCongruence
import IPRADerivations.DiophantineNumberTheory.SignedMultiples
import IPRADerivations.Foundations.SignedSumLemmas

/-! # The two support tests in integral coordinates

For A = 2f + g and B = g the first tested column equals
2(f − (r−1)g). Cancel two in the signed equality before
reducing modulo P, so the argument also works when P is even.
The second test uses only the matrix image of g. -/

set_option autoImplicit false
set_option maxHeartbeats 1300000
set_option maxRecDepth 27700

namespace LeanProofs.IPRA.DiophantineNumberTheory.QuadraticTracePairing.Columns

open_ipra
open LeanProofs.IPRA.OrderTactics (one_le_of_mul_left one_le_of_mul_right)
open SignedEuclidean (remainder subst_remainder quotient multiple_of_zero zero_of_multiple)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def intrinsic (R f g : ZB) (N P r y : PTm n) : Fm PTm n :=
  (Fm.all (lt (var 0) (Syn.shift N) ⟶
    remainder (f.val (var 0) (Syn.shift y) -
      (ZT.ofNat (Syn.shift r) - ZT.ofNat one) * g.val (var 0) (Syn.shift y)) (Syn.shift P) ≐ zero)) ⋏
  le one (ZB.testDiv (ZB.action R g) N (ZB.actionArgs N P y) P)

ipra_subst intrinsic [Syn.shift_subst,Syn.subst_shift,subst_remainder,ZT.subst_sub,
  ZT.subst_ofNat,ZT.subst_mul,ZB.subst_val,ZB.subst_testDiv,ZB.subst_actionArgs]

private theorem double_delta (r : PTm n) {D A B f g : ZT n}
    (he : Γ ⊢[PRAAx] ZT.eq D (A - (ZT.ofNat (two*r) - ZT.ofNat one)*B))
    (ha : Γ ⊢[PRAAx] ZT.eq A (ZT.ofNat two*f + ZT.ofNat one*g))
    (hb : Γ ⊢[PRAAx] ZT.eq B g) :
    Γ ⊢[PRAAx] ZT.eq D (ZT.ofNat two * (f - (ZT.ofNat r - ZT.ofNat one)*g)) := by
  ipra_zlc he + ha - (𝔞 (two*r) - 1) * hb

theorem delta_on_integral (A B f g : ZB) (N P r x y : PTm n)
    (ha : Γ ⊢[PRAAx] ZB.combination A f g N x y y (ZT.ofNat two) (ZT.ofNat one))
    (hb : Γ ⊢[PRAAx] ZB.sameOn B g N x y) :
    Γ ⊢[PRAAx] Fm.all (lt (var 0) (Syn.shift N) ⟶
      ZT.eq ((delta A B).val (var 0) (Syn.shift (data N P r x)))
        (ZT.ofNat two * (f.val (var 0) (Syn.shift y) -
          (ZT.ofNat (Syn.shift r) - ZT.ofNat one) * g.val (var 0) (Syn.shift y)))) := by
  ipra_enter [_hi] using [subst_data]
  refine double_delta _ (delta_at A B _ _ _ _ _) ?_ hb.allImpOpen
  simpa only [ZT.subst_ofNat,two,one,PTm.subst_succ,PTm.subst_zero,Syn.shift] using! ha.allImpOpen

private theorem cancel_double {P : PTm n} {D z : ZT n}
    (hp : Γ ⊢[PRAAx] le one P) (hd : Γ ⊢[PRAAx] ZT.eq D (ZT.ofNat two*z))
    (h : Γ ⊢[PRAAx] remainder D (two*P) ≐ zero) :
    Γ ⊢[PRAAx] remainder z P ≐ zero := by
  have e := multiple_of_zero (Common.one_le_two_mul P hp) h
  refine zero_of_multiple (quotient D (two*P)) hp (ZT.cancel_pos Common.two_pos ?_)
  ipra_zlc e - hd

private theorem restore_double {P : PTm n} {D z : ZT n}
    (hp : Γ ⊢[PRAAx] le one P) (hd : Γ ⊢[PRAAx] ZT.eq D (ZT.ofNat two*z))
    (h : Γ ⊢[PRAAx] remainder z P ≐ zero) :
    Γ ⊢[PRAAx] remainder D (two*P) ≐ zero := by
  have e := multiple_of_zero hp h
  refine zero_of_multiple (quotient z P) (Common.one_le_two_mul P hp) ?_
  ipra_zlc hd + 2 * e

private theorem lifted (B g : ZB) (N P r x y : PTm n)
    (hb : Γ ⊢[PRAAx] ZB.sameOn B g N x y) :
    Γ ⊢[PRAAx] ZB.sameOn (lift B) g N (data N P r x) y := by
  unfold ZB.sameOn
  ipra_enter [_hi] using [subst_data]
  exact ZT.eq_trans (lift_at B _ _ _ _ _) hb.allImpOpen

theorem intrinsic_of_check (R A B f g : ZB) (N P r x y : PTm n)
    (hp : Γ ⊢[PRAAx] le one P)
    (ha : Γ ⊢[PRAAx] ZB.combination A f g N x y y (ZT.ofNat two) (ZT.ofNat one))
    (hb : Γ ⊢[PRAAx] ZB.sameOn B g N x y)
    (h : Γ ⊢[PRAAx] le one (check R A B N P r x)) :
    Γ ⊢[PRAAx] intrinsic R f g N P r y := by
  have d := delta_on_integral A B f g N P r x y ha hb
  have m := ZB.action_congr R _ _ N P _ _ (lifted B g N P r x y hb)
  refine .andI ?_ (ZB.testDiv_congr _ _ _ _ _ _ hp m (one_le_of_mul_right h))
  ipra_enter [hi] with [hp,h] using [subst_check]
  have hd := d.allImpOpen
  simp only [Syn.shift,subst_data] at hd
  exact cancel_double hp hd
    (ZB.divides_at (delta A B) _ _ _ _ (one_le_of_mul_left h) hi)

theorem check_of_intrinsic (R A B f g : ZB) (N P r x y : PTm n)
    (hp : Γ ⊢[PRAAx] le one P)
    (ha : Γ ⊢[PRAAx] ZB.combination A f g N x y y (ZT.ofNat two) (ZT.ofNat one))
    (hb : Γ ⊢[PRAAx] ZB.sameOn B g N x y)
    (h : Γ ⊢[PRAAx] intrinsic R f g N P r y) :
    Γ ⊢[PRAAx] le one (check R A B N P r x) := by
  have d := delta_on_integral A B f g N P r x y ha hb
  have m := ZB.action_congr R _ _ N P _ _ (lifted B g N P r x y hb)
  refine Common.one_le_mul _ _ (ZB.testDiv_of_all (delta A B) _ _ _ ?_)
    (ZB.testDiv_congr _ _ _ _ _ _ hp (ZB.sameOn_symm m) h.andE₂)
  ipra_enter [_hi] with [hp] using [subst_data,two]
  have hd := d.allImpOpen
  simp only [Syn.shift,subst_data] at hd
  exact restore_double hp hd h.andE₁.allImpOpen

#print axioms subst_intrinsic
#print axioms delta_on_integral
#print axioms intrinsic_of_check
#print axioms check_of_intrinsic

end LeanProofs.IPRA.DiophantineNumberTheory.QuadraticTracePairing.Columns
