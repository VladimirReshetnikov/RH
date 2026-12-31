import IPRADerivations.Core.LogicTactics
import IPRADerivations.Foundations.ChineseRemainder
import IPRADerivations.Foundations.SignedDotRemainder
import IPRADerivations.Core.Parity

/-! # Signed dot products with weights congruent to one

Reducing the dot product recovers the ordinary sum of the digits
of the second column, modulo the same modulus. In particular, either
choice of sign gives weight one modulo two. -/

set_option autoImplicit false

namespace LeanProofs.IPRA.ZB

open_ipra
open LeanProofs.IPRA.Foundations.ChineseRemainder (rem_sum_congr)
open LeanProofs.IPRA.DiophantineNumberTheory.SignedEuclidean
  (remainder subst_remainder remainder_of_divmod)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def unitWeights (b : ZB) (N x m : PTm n) :=
  Fm.all (lt (var 0) (Syn.shift N) ⟶
    remainder (b.val (var 0) (Syn.shift x)) (Syn.shift m) ≐ one)

def readsDigits (q : ZB) (t : PTm 2) (N y z m : PTm n) :=
  Fm.all (lt (var 0) (Syn.shift N) ⟶
    remainder (q.val (var 0) (Syn.shift y)) (Syn.shift m) ≐ inst2 t (var 0) (Syn.shift z))

ipra_subst unitWeights [subst_remainder,subst_val]
ipra_subst readsDigits [subst_remainder,subst_val,subst_inst2]

theorem dot_mod_sum (b q : ZB) (t : PTm 2) (N x y z m : PTm n)
    (hm : Γ ⊢[PRAAx] le one m) (hb : Γ ⊢[PRAAx] unitWeights b N x m)
    (hq : Γ ⊢[PRAAx] readsDigits q t N y z m) :
    Γ ⊢[PRAAx] remainder (dot b q N x y) m ≐ rem (ap2 (sumF t) N z) m := by
  refine (dot_remainder b q N x y m hm).eqTrans
    (rem_sum_congr (digitBody b q) t (Common.pos_of_one_le hm) ?_)
  ipra_enter [_hi] using [subst_pairT]
  have e := (digitBody_at b q _ _ _ _).eqTrans (congrMul hb.allImpOpen hq.allImpOpen)
  exact congrAp2 remF (e.eqTrans (one_mul _)) (.eqRefl _)

theorem remainder_of_sign (a : ZT n)
    (h : Γ ⊢[PRAAx] ZT.eq a (ZT.ofNat one) ⋎ ZT.eq a (-ZT.ofNat one)) :
    Γ ⊢[PRAAx] remainder a two ≐ one := by
  ipra_rcases h as pos | neg
  · refine remainder_of_divmod two one a (ZT.ofNat zero) (Common.one_le_succ one) ?_ (le_refl two)
    ipra_lc [two] ZT.toZ_eq pos
  · refine remainder_of_divmod two one a (-ZT.ofNat one) (Common.one_le_succ one) ?_ (le_refl two)
    ipra_lc [two] ZT.toZ_eq neg

#print axioms subst_unitWeights
#print axioms subst_readsDigits
#print axioms dot_mod_sum
#print axioms remainder_of_sign

end LeanProofs.IPRA.ZB
