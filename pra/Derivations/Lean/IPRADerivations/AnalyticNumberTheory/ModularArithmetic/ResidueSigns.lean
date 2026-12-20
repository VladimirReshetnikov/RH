import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.ModArith
import IPRADerivations.Core.CongruenceTactic
import IPRADerivations.Core.ParityArith
import IPRADerivations.Foundations.ChineseRemainder
import IPRADerivations.Foundations.GuardedTotalization

/-! # Multiplication by signs modulo a positive integer

The parity bit selects one or the predecessor of the modulus.
The signs compose by parity addition and act as involutions on reduced residues.
-/

namespace LeanProofs.IPRA.AnalyticNumberTheory.ResidueSigns

open_ipra exports
open LeanProofs.IPRA.AnalyticNumberTheory.GRH (rem_add_mul' rem_mul_congr rem_rem')
open LeanProofs.IPRA.Foundations.GuardedTotalization (sel sel_zero sel_one)
open LeanProofs.IPRA.Foundations.ChineseRemainder (rem_of_balanced_add)

set_option autoImplicit false
set_option maxHeartbeats 480000

variable {k : ℕ} {Γ : List (Fm PTm k)}

/-- The two numerical signs used by the original residue determinant. -/
def residueSignBit (q b : PTm k) : PTm k := sel b (monus q one) one

ipra_subst residueSignBit [sel, PTm.subst_monus, ConciseIPRA.PTm.subst_succ, ConciseIPRA.PTm.subst_zero]

/-- Equal sign bits give the same coded residue sign. -/
theorem residue_sign_bit_congr (q : PTm k) {a b : PTm k} (h : Γ ⊢[PRAAx] a ≐ b) :
    Γ ⊢[PRAAx] residueSignBit q a ≐ residueSignBit q b := by
  ipra_congr (residueSignBit (var 0) (var 1) : PTm 2) with [.eqRefl q, h]

/-- If two terms sum to zero modulo a positive modulus, one is the
negative of the other. Neither input has to be reduced. -/
theorem rem_neg_of_sum_zero (q a b : PTm k) (hq : Γ ⊢[PRAAx] le one q)
    (pair : Γ ⊢[PRAAx] rem (b+a) q ≐ zero) :
    Γ ⊢[PRAAx] rem b q ≐ rem (monus q one * a) q := by
  have pos := Common.pos_of_one_le hq
  have eq : Γ ⊢[PRAAx] monus q one * a + a ≐ q*a :=
    (congrAdd (.eqRefl _) (one_mul a).eqSymm).eqTrans ((add_mul _ _ _).eqSymm.eqTrans
      (congrMul ((add_comm _ _).eqTrans (eq_add_of_le hq).eqSymm) (.eqRefl a)))
  have multiple : Γ ⊢[PRAAx] rem (q*a) q ≐ zero :=
    (congrAp2 remF (zero_add _).eqSymm (.eqRefl q)).eqTrans ((rem_add_mul' pos).eqTrans (rem_zero q))
  exact rem_of_balanced_add pos (.eqRefl (b+a)) eq (.eqRefl (rem a q)) (pair.eqTrans multiple.eqSymm)

private theorem neg_sign_square (q : PTm k) (hq : Γ ⊢[PRAAx] le one q) :
    Γ ⊢[PRAAx] rem one q ≐ rem (monus q one * monus q one) q := by
  refine rem_neg_of_sum_zero q (monus q one) one hq ?_
  have eq := (eq_add_of_le hq).eqSymm.eqTrans ((Common.mul_one_right q).eqSymm.eqTrans (zero_add _).eqSymm)
  exact (congrAp2 remF eq (.eqRefl q)).eqTrans
    ((rem_add_mul' (Common.pos_of_one_le hq)).eqTrans (rem_zero q))

private theorem par_one_bit : Γ ⊢[PRAAx] par (one : PTm k) ≐ one :=
  (par_succ zero).eqTrans ((congrMonus (.eqRefl _) par_zero).eqTrans (monus_zero _))

private theorem par_bit {b : PTm k} (h : Γ ⊢[PRAAx] (b ≐ zero) ⋎ (b ≐ one)) :
    Γ ⊢[PRAAx] par b ≐ b :=
  .orE h (((congrAp1 parF Prf.hyp0).eqTrans par_zero).eqTrans Prf.hyp0.eqSymm)
    (((congrAp1 parF Prf.hyp0).eqTrans par_one_bit).eqTrans Prf.hyp0.eqSymm)

/-- The sign of the sum of two parity bits is the product of their
literal residue signs. -/
theorem residue_sign_add_bits (q a b : PTm k)
    (hq : Γ ⊢[PRAAx] le one q)
    (ha : Γ ⊢[PRAAx] (a ≐ zero) ⋎ (a ≐ one)) (hb : Γ ⊢[PRAAx] (b ≐ zero) ⋎ (b ≐ one)) :
    Γ ⊢[PRAAx] rem (residueSignBit q (par (a+b))) q ≐ rem (residueSignBit q a * residueSignBit q b) q := by
  have pa := par_bit ha
  refine .orE hb ?_ ?_
  · let Δ := (b ≐ zero) :: Γ
    have bit : Δ ⊢[PRAAx] b ≐ zero := Prf.hyp0
    have unchanged := (congrAp1 parF ((congrAdd (.eqRefl a) bit).eqTrans (add_zero a))).eqTrans pa.wk
    have product : Δ ⊢[PRAAx] residueSignBit q a * residueSignBit q b ≐ residueSignBit q a :=
      (congrMul (.eqRefl (residueSignBit q a)) (sel_zero bit)).eqTrans
      ((mul_comm _ _).eqTrans (one_mul _))
    exact congrAp2 remF ((residue_sign_bit_congr q unchanged).eqTrans product.eqSymm) (.eqRefl q)
  · let Δ := (b ≐ one) :: Γ
    have bit : Δ ⊢[PRAAx] b ≐ one := Prf.hyp0
    have flip : Δ ⊢[PRAAx] par (a+b) ≐ monus one a :=
      (congrAp1 parF ((congrAdd (.eqRefl a) bit).eqTrans (succ_eq_add_one _).eqSymm)).eqTrans
        ((par_succ a).eqTrans (congrMonus (.eqRefl one) pa.wk))
    refine .orE ha.wk ?_ ?_
    · have bitA : (a ≐ zero) :: Δ ⊢[PRAAx] a ≐ zero := Prf.hyp0
      have left : (a ≐ zero) :: Δ ⊢[PRAAx] residueSignBit q (par (a+b)) ≐ monus q one :=
        sel_one (flip.wk.eqTrans ((congrMonus (.eqRefl one) bitA).eqTrans (monus_zero one)))
      have right : (a ≐ zero) :: Δ ⊢[PRAAx] residueSignBit q a * residueSignBit q b ≐ monus q one :=
        (congrMul (sel_zero bitA) (sel_one bit.wk)).eqTrans (one_mul (monus q one))
      exact congrAp2 remF (left.eqTrans right.eqSymm) (.eqRefl q)
    · have bitA : (a ≐ one) :: Δ ⊢[PRAAx] a ≐ one := Prf.hyp0
      have left : (a ≐ one) :: Δ ⊢[PRAAx] residueSignBit q (par (a+b)) ≐ one :=
        sel_zero (flip.wk.eqTrans ((congrMonus (.eqRefl one) bitA).eqTrans (monus_self one)))
      have right : (a ≐ one) :: Δ ⊢[PRAAx] residueSignBit q a * residueSignBit q b ≐ monus q one * monus q one :=
        congrMul (sel_one bitA) (sel_one bit.wk)
      exact (congrAp2 remF left (.eqRefl q)).eqTrans
        ((neg_sign_square q hq.wk.wk).eqTrans (congrAp2 remF right.eqSymm (.eqRefl q)))

/-- Applying two residue signs in succession applies the sign of
their combined parity, at the same modulus. -/
theorem residue_sign_nested (q a b x : PTm k) (hq : Γ ⊢[PRAAx] le one q)
    (ha : Γ ⊢[PRAAx] (a ≐ zero) ⋎ (a ≐ one)) (hb : Γ ⊢[PRAAx] (b ≐ zero) ⋎ (b ≐ one)) :
    Γ ⊢[PRAAx] rem (residueSignBit q a * rem (residueSignBit q b * x) q) q ≐
      rem (residueSignBit q (par (a+b)) * x) q := by
  have pos := Common.pos_of_one_le hq
  exact (rem_mul_congr pos (.eqRefl _) (rem_rem' _ pos)).eqTrans
    ((congrAp2 remF (mul_assoc _ _ _).eqSymm (.eqRefl q)).eqTrans
      (rem_mul_congr pos (residue_sign_add_bits q a b hq ha hb).eqSymm (.eqRefl _)))

/-- One more negation advances the parity counter. -/
theorem residue_sign_succ (q n a : PTm k) (hq : Γ ⊢[PRAAx] le one q) :
    Γ ⊢[PRAAx] rem (monus q one * rem (residueSignBit q (par n) * a) q) q ≐
      rem (residueSignBit q (par (succ n)) * a) q := by
  have weight : Γ ⊢[PRAAx] residueSignBit q one ≐ monus q one := sel_one (.eqRefl one)
  have parity : Γ ⊢[PRAAx] par (one + par n) ≐ par (succ n) :=
    (congrAp1 parF (congrAdd par_one_bit.eqSymm (.eqRefl (par n)))).eqTrans
      ((par_add one n).eqSymm.eqTrans (congrAp1 parF ((add_comm one n).eqTrans (succ_eq_add_one n).eqSymm)))
  exact (congrAp2 remF (congrMul weight.eqSymm (.eqRefl _)) (.eqRefl q)).eqTrans
    ((residue_sign_nested q one (par n) a hq (.orI₂ (.eqRefl one)) (par_cases n)).eqTrans
      (congrAp2 remF (congrMul (residue_sign_bit_congr q parity) (.eqRefl a)) (.eqRefl q)))

/-- Applying a sign a second time recovers the original reduced value. -/
theorem residue_sign_cancel (q a x y : PTm k) (hq : Γ ⊢[PRAAx] le one q)
    (ha : Γ ⊢[PRAAx] (a ≐ zero) ⋎ (a ≐ one))
    (hx : Γ ⊢[PRAAx] rem x q ≐ x) (hy : Γ ⊢[PRAAx] y ≐ rem (residueSignBit q a * x) q) :
    Γ ⊢[PRAAx] rem (residueSignBit q a * y) q ≐ x := by
  have square : Γ ⊢[PRAAx] residueSignBit q (par (a+a)) ≐ one := sel_zero (par_self_add a)
  exact (congrAp2 remF (congrMul (.eqRefl _) hy) (.eqRefl q)).eqTrans
    ((residue_sign_nested q a a x hq ha ha).eqTrans
      ((congrAp2 remF ((congrMul square (.eqRefl x)).eqTrans (one_mul x)) (.eqRefl q)).eqTrans hx))

/-- Changing a sign preserves vanishing, including at modulus one. -/
theorem residue_sign_zero_iff (q a x y : PTm k) (hq : Γ ⊢[PRAAx] le one q)
    (ha : Γ ⊢[PRAAx] (a ≐ zero) ⋎ (a ≐ one))
    (hx : Γ ⊢[PRAAx] rem x q ≐ x) (hy : Γ ⊢[PRAAx] y ≐ rem (residueSignBit q a * x) q) :
    Γ ⊢[PRAAx] Fm.iff (x ≐ zero) (y ≐ zero) := by
  have back := residue_sign_cancel q a x y hq ha hx hy
  refine .iffI ?_ ?_
  · ipra_enter [hz] with [hy]
    exact hy.eqTrans ((congrAp2 remF (mul_eq_zero_of_right hz) (.eqRefl q)).eqTrans (rem_zero q))
  · ipra_enter [hz] with [back]
    exact back.eqSymm.eqTrans ((congrAp2 remF (mul_eq_zero_of_right hz) (.eqRefl q)).eqTrans (rem_zero q))

end LeanProofs.IPRA.AnalyticNumberTheory.ResidueSigns
