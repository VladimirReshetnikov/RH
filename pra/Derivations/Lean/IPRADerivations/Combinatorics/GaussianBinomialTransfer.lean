import IPRADerivations.Combinatorics.GaussianBinomialTransferRows
import IPRADerivations.Foundations.BoundedInduction

/-! # Removing a segment from the Gaussian binomial expansion

The signed convolution has the same two-variable recurrence as the
shorter Gaussian row. Outer induction extends the width of the removed
segment. Inner induction solves for each coefficient by addition and
cancellation in the ring of differences. -/

set_option autoImplicit false
set_option maxHeartbeats 820000

namespace LeanProofs.IPRA.Combinatorics.GaussianBinomial

open_ipra
open LeanProofs.IPRA.Foundations.PowerStaircase (staircase subst_staircase stair_succ)

variable {n : ℕ} {Γ : List (Fm PTm n)} {q a t i r : PTm n}

def transferValue (q a t i : PTm n) := pw q (t*i) * staircase q i * qBinom q (monus a t) i

ipra_subst transferValue [subst_staircase,subst_qBinom]

theorem transferValue_step (hq : Γ ⊢[PRAAx] le two q) (ht : Γ ⊢[PRAAx] lt t a) (i : PTm n) :
    Γ ⊢[PRAAx] transferValue q a t (succ i) ≐
      transferValue q a (succ t) (succ i) + pw q t * transferValue q a (succ t) i := by
  have e := qBinom_opposite hq (monus a (succ t)) i
  ipra_rw [← Common.monus_succ_of_lt ht] at e using [subst_qBinom]
  have p : Γ ⊢[PRAAx] pw q (t*succ i) * pw q (succ i) ≐ pw q (succ t * succ i) := by ipra_pow_eq
  have s : Γ ⊢[PRAAx] pw q (t*succ i) * pw q i ≐ pw q t * pw q (succ t * i) := by ipra_pow_eq
  unfold transferValue
  ipra_rw [e,stair_succ,← p]
  ipra_lc 𝔞 (staircase q i * qBinom q (monus a (succ t)) i) * natEq s

private theorem initial_width (hq : Γ ⊢[PRAAx] le two q) (a i : PTm n) :
    Γ ⊢[PRAAx] ZT.eq (transferSum q a zero i) (ZT.ofNat (transferValue q a zero i)) := by
  unfold transferValue
  ipra_rw [monus_zero,zero_mul,pw_zero,one_mul] using [ZT.subst_eq,ZT.subst_ofNat,subst_qBinom]
  exact ZT.derive (transfer_width_zero hq a i)

private theorem initial_index (hq : Γ ⊢[PRAAx] le two q) (a t : PTm n) :
    Γ ⊢[PRAAx] ZT.eq (transferSum q a t zero) (ZT.ofNat (transferValue q a t zero)) := by
  unfold transferValue
  ipra_rw [mul_zero,pw_zero,one_mul] using [ZT.subst_eq,ZT.subst_ofNat]
  apply ZT.derive
  rw [transfer_index_zero hq]
  simp only [ZT.toZ_ofNat,Q.mk_mul,map_mul,natEq (qBinom_zero_right hq a),
    natEq (qBinom_zero_right hq (monus a t))]

private theorem recover (hq : Γ ⊢[PRAAx] le two q) (ht : Γ ⊢[PRAAx] lt t a)
    (prev : Γ ⊢[PRAAx] ZT.eq (transferSum q a t (succ i)) (ZT.ofNat (transferValue q a t (succ i))))
    (ih : Γ ⊢[PRAAx] ZT.eq (transferSum q a (succ t) i) (ZT.ofNat (transferValue q a (succ t) i))) :
    Γ ⊢[PRAAx] ZT.eq (transferSum q a (succ t) (succ i))
      (ZT.ofNat (transferValue q a (succ t) (succ i))) := by
  apply ZT.derive
  have h := ZT.toZ_eq prev
  rw [transfer_row_step hq a t i,ZT.toZ_eq ih] at h
  simp only [ZT.toZ_ofNat,natEq (transferValue_step hq ht i),Q.mk_add,map_add,Q.mk_mul,map_mul] at h ⊢
  exact _root_.add_right_cancel h

private def verified (q a t r : PTm n) :=
  Fm.all (lt (var 0) (Syn.shift (succ r)) ⟶
    ZT.eq (transferSum (Syn.shift q) (Syn.shift a) (Syn.shift t) (var 0))
      (ZT.ofNat (transferValue (Syn.shift q) (Syn.shift a) (Syn.shift t) (var 0))))

ipra_subst verified [Syn.shift_subst,Syn.subst_shift,ZT.subst_eq,ZT.subst_ofNat,
  subst_transferSum,subst_transferValue]

private theorem verified_at (h : Γ ⊢[PRAAx] verified q a t r) (hi : Γ ⊢[PRAAx] le i r) :
    Γ ⊢[PRAAx] ZT.eq (transferSum q a t i) (ZT.ofNat (transferValue q a t i)) := by
  unfold verified at h
  ipra_elim h at i with [Order.lt_succ_of_le hi] using [ZT.subst_eq,ZT.subst_ofNat,
    subst_transferSum,subst_transferValue]

private theorem next_row (hq : Γ ⊢[PRAAx] le two q) (ht : Γ ⊢[PRAAx] lt t a)
    (h : Γ ⊢[PRAAx] verified q a t r) (hi : Γ ⊢[PRAAx] le i r) :
    Γ ⊢[PRAAx] ZT.eq (transferSum q a (succ t) i) (ZT.ofNat (transferValue q a (succ t) i)) := by
  ipra_induct_upto i using [ZT.subst_eq,ZT.subst_ofNat,subst_transferSum,subst_transferValue]
  · exact initial_index hq _ _
  ipra_step [ih,hj] with [hq,ht,h,hi] using [ZT.subst_eq,ZT.subst_ofNat,
    subst_transferSum,subst_transferValue,subst_verified]
  exact recover hq ht (verified_at h (le_trans hj hi)) ih

private theorem verify (hq : Γ ⊢[PRAAx] le two q) (ht : Γ ⊢[PRAAx] le t a) (r : PTm n) :
    Γ ⊢[PRAAx] verified q a t r := by
  ipra_binduct_upto t using [subst_verified]
  · unfold verified
    ipra_enter [_hi] with [hq] using [ZT.subst_eq,ZT.subst_ofNat,subst_transferSum,subst_transferValue]
    exact initial_width hq _ _
  ipra_step [ih,hs] with [hq,ht] using [subst_verified]
  have ha := lt_of_lt_of_le hs ht
  unfold verified
  ipra_enter [hi] with [hq,ha,ih] using [ZT.subst_eq,ZT.subst_ofNat,
    subst_transferSum,subst_transferValue,subst_verified]
  exact next_row hq ha ih (Order.le_of_lt_succ hi)

/-- Signed convolution with Gaussian multichoose removes t factors.
The result also holds beyond the remaining degree a−t, where it is zero. -/
theorem transfer_sum (hq : Γ ⊢[PRAAx] le two q) (ht : Γ ⊢[PRAAx] le t a) (i : PTm n) :
    Γ ⊢[PRAAx] ZT.eq (transferSum q a t i)
      (ZT.ofNat (pw q (t*i) * staircase q i * qBinom q (monus a t) i)) :=
  verified_at (verify hq ht i) (le_refl i)

#print axioms transferValue_step
#print axioms transfer_sum

end LeanProofs.IPRA.Combinatorics.GaussianBinomial
