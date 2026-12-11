import IPRADerivations.Core.BinderTactics
import IPRADerivations.AnalyticNumberTheory.GRH.ChangedLevel.Characters.RetainedCharacterReductionKernel

/-! The actual lower-level digits obtained by dividing the exponent of
an explicit unit lift, when the original unit kernel is trivial. -/

set_option autoImplicit false

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.RetainedCharacterDescendedDigits

open_ipra
open LeanProofs.IPRA.AnalyticNumberTheory.CoprimeModulus (cop_mul)
open LeanProofs.IPRA.AnalyticNumberTheory.CrtBijection (rem_small)
open LeanProofs.IPRA.AnalyticNumberTheory.Multiplicative (rem_lt' gcd_rem)
open LeanProofs.IPRA.AnalyticNumberTheory.Order (phi_pos)
open LeanProofs.IPRA.AnalyticNumberTheory.PowerResidue (gcd_one_left)
open LeanProofs.IPRA.AnalyticNumberTheory.SievePairSum (subst_gcd')
open LeanProofs.IPRA.Foundations.ChineseRemainder (rem_mul_congr_both)
open ChangedLevelExponentPacketBounds (totient_scale)
open ChangedLevelUnitLift (liftUnit lift_unit subst_liftUnit)
open ChangedLevelUnitProducts (unit_project)
open GeneratedExponentTables (count)
open RawExponentTableProgram (totientT subst_totientT)
open RetainedCharacterReductionKernel (kernelTrivial exponent_fiber exponent_quotient)
open RetainedCharacterUnitExponent (exponent exponent_one exponent_product subst_exponent)
open RetainedCyclicCharacter (scaled_remainder)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def lowerExponent (Q o m r : PTm n) : PTm n :=
  quo (exponent Q o (liftUnit r m Q)) (quo (totientT Q) (totientT m))

ipra_subst lowerExponent [quo, subst_ap2, subst_exponent, subst_totientT, subst_liftUnit]

def lowerDigit (Q o m r : PTm n) : PTm n :=
  eqb (gcd r m) one*succ (lowerExponent Q o m r)

theorem subst_lowerDigit {k : ℕ} (σ : Fin n → PTm k) (Q o m r : PTm n) :
    Syn.subst σ (lowerDigit Q o m r) =
      lowerDigit (Syn.subst σ Q) (Syn.subst σ o) (Syn.subst σ m) (Syn.subst σ r) := by
  simp only [lowerDigit, subst_lowerExponent, subst_eqb, subst_gcd', PTm.subst_mul, one,
    PTm.subst_zero, PTm.subst_succ]

theorem lower_digit_unit (Q o m r : PTm n) (hu : Γ ⊢[PRAAx] gcd r m ≐ one) :
    Γ ⊢[PRAAx] lowerDigit Q o m r ≐ succ (lowerExponent Q o m r) :=
  (congrMul (eqb_of_eq hu) (.eqRefl _)).eqTrans (one_mul _)

theorem lower_digit_nonunit (Q o m r : PTm n) (hu : Γ ⊢[PRAAx] neg (gcd r m ≐ one)) :
    Γ ⊢[PRAAx] lowerDigit Q o m r ≐ zero :=
  (congrMul (eqb_of_ne hu) (.eqRefl _)).eqTrans (zero_mul _)

theorem lower_exponent_bounds (Q o m r : PTm n)
    (hQ : Γ ⊢[PRAAx] Q ≐ succ (pred Q)) (hm : Γ ⊢[PRAAx] m ≐ succ (pred m))
    (hmQ : Γ ⊢[PRAAx] dvd m Q) (ho : Γ ⊢[PRAAx] lt o (count Q))
    (ht : Γ ⊢[PRAAx] kernelTrivial Q o m) (hr : Γ ⊢[PRAAx] lt r m) (hu : Γ ⊢[PRAAx] gcd r m ≐ one) :
    let v := quo (totientT Q) (totientT m)
    Γ ⊢[PRAAx] lt (lowerExponent Q o m r) (totientT m) ⋏
      (v*lowerExponent Q o m r ≐ exponent Q o (liftUnit r m Q)) :=
  exponent_quotient Q o m (liftUnit r m Q) hQ hm hmQ ho ht (lift_unit hm hQ hmQ hr hu).andE₂.andE₂

/-- Lifting a reduced unit recovers its original exponent after exact
rescaling of the computed lower exponent. -/
theorem lower_exponent_recovers (Q o m u : PTm n)
    (hQ : Γ ⊢[PRAAx] Q ≐ succ (pred Q)) (hm : Γ ⊢[PRAAx] m ≐ succ (pred m))
    (hmQ : Γ ⊢[PRAAx] dvd m Q) (ho : Γ ⊢[PRAAx] lt o (count Q))
    (ht : Γ ⊢[PRAAx] kernelTrivial Q o m) (hu : Γ ⊢[PRAAx] gcd u Q ≐ one) :
    Γ ⊢[PRAAx] quo (totientT Q) (totientT m)*lowerExponent Q o m (rem u m) ≐ exponent Q o u := by
  let r := rem u m
  have hr := rem_lt' hm u
  have ur := unit_project hm hmQ hu
  have reads := lift_unit hm hQ hmQ hr ur
  exact (lower_exponent_bounds Q o m r hQ hm hmQ ho ht hr ur).andE₂.eqTrans
    (exponent_fiber Q o m (liftUnit r m Q) u hQ hm hmQ ho ht reads.andE₂.andE₂ hu reads.andE₂.andE₁)

theorem lower_digit_bound (Q o m r : PTm n)
    (hQ : Γ ⊢[PRAAx] Q ≐ succ (pred Q)) (hm : Γ ⊢[PRAAx] m ≐ succ (pred m))
    (hmQ : Γ ⊢[PRAAx] dvd m Q) (ho : Γ ⊢[PRAAx] lt o (count Q))
    (ht : Γ ⊢[PRAAx] kernelTrivial Q o m) (hr : Γ ⊢[PRAAx] lt r m) :
    Γ ⊢[PRAAx] lt (lowerDigit Q o m r) (succ (totientT m)) := by
  refine .orE (eq_or_ne (gcd r m) one) ?_ ?_
  · ipra_branch hu with [hQ, hm, hmQ, ho, ht, hr]
    exact lt_congr (lower_digit_unit Q o m r hu).eqSymm (.eqRefl _)
      (Order.succ_le_succ (lower_exponent_bounds Q o m r hQ hm hmQ ho ht hr hu).andE₁)
  · ipra_branch hu
    exact lt_congr (lower_digit_nonunit Q o m r hu).eqSymm (.eqRefl _) (zero_lt_succ _)

theorem lower_digit_identity (Q o m : PTm n)
    (hQ : Γ ⊢[PRAAx] Q ≐ succ (pred Q)) (hm : Γ ⊢[PRAAx] m ≐ succ (pred m))
    (hmQ : Γ ⊢[PRAAx] dvd m Q) (ho : Γ ⊢[PRAAx] lt o (count Q))
    (ht : Γ ⊢[PRAAx] kernelTrivial Q o m) :
    Γ ⊢[PRAAx] lowerDigit Q o m (rem one m) ≐ one := by
  let v := quo (totientT Q) (totientT m)
  have hu := gcd_one_left (Γ := Γ) Q
  have reads := (lower_exponent_recovers Q o m one hQ hm hmQ ho ht hu).eqTrans (exponent_one Q o ho)
  have zero := mul_eq_cancel_at (Common.pos_of_one_le (totient_scale m Q hm hQ hmQ).andE₁)
    (reads.eqTrans (mul_zero v).eqSymm)
  exact (lower_digit_unit Q o m (rem one m) (unit_project hm hmQ hu)).eqTrans (congrSucc zero)

/-- The lower exponents add modulo the smaller totient at every product
of actual units modulo the divisor. -/
theorem lower_exponent_product (Q o m r s : PTm n)
    (hQ : Γ ⊢[PRAAx] Q ≐ succ (pred Q)) (hm : Γ ⊢[PRAAx] m ≐ succ (pred m))
    (hmQ : Γ ⊢[PRAAx] dvd m Q) (ho : Γ ⊢[PRAAx] lt o (count Q))
    (ht : Γ ⊢[PRAAx] kernelTrivial Q o m) (hr : Γ ⊢[PRAAx] lt r m) (hs : Γ ⊢[PRAAx] lt s m)
    (hu : Γ ⊢[PRAAx] gcd r m ≐ one) (hv : Γ ⊢[PRAAx] gcd s m ≐ one) :
    Γ ⊢[PRAAx] lowerExponent Q o m (rem (r*s) m) ≐
      rem (lowerExponent Q o m r+lowerExponent Q o m s) (totientT m) := by
  let u := liftUnit r m Q
  let v := liftUnit s m Q
  let k := quo (totientT Q) (totientT m)
  let h := totientT m
  let H := totientT Q
  let R := rem (r*s) m
  let U := lowerExponent Q o m r
  let V := lowerExponent Q o m s
  have ur := lift_unit hm hQ hmQ hr hu
  have vr := lift_unit hm hQ hmQ hs hv
  have units := cop_mul hQ ur.andE₂.andE₂ vr.andE₂.andE₂
  have same : Γ ⊢[PRAAx] rem (u*v) m ≐ R :=
    rem_mul_congr_both hm (ur.andE₂.andE₁.eqTrans (rem_small hm hr).eqSymm)
      (vr.andE₂.andE₁.eqTrans (rem_small hm hs).eqSymm)
  have sameProd : Γ ⊢[PRAAx] lowerExponent Q o m (rem (u*v) m) ≐ lowerExponent Q o m R := by
    ipra_congr (lowerExponent (var 0) (var 1) (var 2) (var 3) : PTm 4)
      with [.eqRefl Q, .eqRefl o, .eqRefl m, same] using [subst_lowerExponent]
  have e := lower_exponent_recovers Q o m (u*v) hQ hm hmQ ho ht units
  have rRead := (lower_exponent_bounds Q o m r hQ hm hmQ ho ht hr hu).andE₂
  have sRead := (lower_exponent_bounds Q o m s hQ hm hmQ ho ht hs hv).andE₂
  have ratio := totient_scale m Q hm hQ hmQ
  have scaleInput : Γ ⊢[PRAAx] exponent Q o u+exponent Q o v ≐ k*(U+V) :=
    (congrAdd rRead.eqSymm sRead.eqSymm).eqTrans (mul_add _ _ _).eqSymm
  have scaled := ((congrMul (.eqRefl k) sameProd.eqSymm).eqTrans e).eqTrans
    ((exponent_product Q o u v hQ ho ur.andE₂.andE₂ vr.andE₂.andE₂).eqTrans
      ((congrAp2 remF scaleInput ratio.andE₂).eqTrans
        (scaled_remainder h k (U+V) (Common.one_le_of_pos (phi_pos hm)) ratio.andE₁)))
  exact mul_eq_cancel_at (Common.pos_of_one_le ratio.andE₁) scaled

#print axioms lower_exponent_recovers
#print axioms lower_exponent_product

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.RetainedCharacterDescendedDigits
