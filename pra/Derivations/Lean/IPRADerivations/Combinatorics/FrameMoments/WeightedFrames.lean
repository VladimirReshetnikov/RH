import IPRADerivations.Combinatorics.FrameMoments.Interpolation
import IPRADerivations.Foundations.SignedSumDifference

/-! # Accumulating frame moments over a finite weighted family

For each index, f is its signed weight and t its height. With the flag
false we sum the weights times the j-frame count. With the flag true we
accumulate the weighted interpolation polynomial through degrees below j. -/

set_option autoImplicit false
set_option maxHeartbeats 620000

namespace LeanProofs.IPRA.Combinatorics.FrameMoments

open_ipra exports
open LeanProofs.IPRA.Foundations

variable {n : ℕ} {Γ : List (Fm PTm n)}

def data (q r j x : PTm n) := pairT (pairT q r) (pairT j x)

def weighted (acc : Bool) (f : ZB) (t : PTm 2) (q r j x i : PTm n) : ZT n :=
  f.val i x * (if acc then partialSum true q r (inst2 t i x) j else
    ZT.ofNat (frames q (inst2 t i x) j))

def weightedBody (acc : Bool) (f : ZB) (t : PTm 2) : ZB :=
  let v := weighted acc f t (fstT (fstT (var 1))) (sndT (fstT (var 1)))
    (fstT (sndT (var 1))) (sndT (sndT (var 1))) (var 0)
  ⟨v.pos,v.neg⟩

def total (acc : Bool) (f : ZB) (t : PTm 2) (q r j M x : PTm n) :=
  (weightedBody acc f t).sum M (data q r j x)

def factor (q r j : PTm n) := coefficient true j * ZT.ofNat (tail q r j)

ipra_subst data
ipra_subst total [ZB.subst_sum,subst_data]
ipra_subst factor [ZT.subst_mul,ZT.subst_ofNat,subst_coefficient,subst_tail]

theorem subst_weighted {m : ℕ} (σ : Fin n → PTm m) (acc : Bool) (f : ZB) (t : PTm 2)
    (q r j x i : PTm n) :
    (weighted acc f t q r j x i).subst σ =
      weighted acc f t (Syn.subst σ q) (Syn.subst σ r) (Syn.subst σ j) (Syn.subst σ x) (Syn.subst σ i) := by
  cases acc <;> simp [weighted,ZB.subst_val,subst_inst2,subst_partialSum,subst_frames]

theorem weighted_at (acc : Bool) (f : ZB) (t : PTm 2) (q r j x i : PTm n) :
    Γ ⊢[PRAAx] ZT.eq ((weightedBody acc f t).val i (data q r j x)) (weighted acc f t q r j x i) := by
  change Γ ⊢[PRAAx] ZT.eq ((weighted acc f t (fstT (fstT (var 1))) (sndT (fstT (var 1)))
    (fstT (sndT (var 1))) (sndT (sndT (var 1))) (var 0)).subst ![i,data q r j x]) _
  simp only [subst_weighted,subst_fstT,subst_sndT,Syn.subst_var,Matrix.cons_val_zero,Matrix.cons_val_one]
  unfold data
  ipra_rw [fst_pair,snd_pair,fst_pair,snd_pair,fst_pair,snd_pair] using [ZT.subst_eq,subst_weighted]
  exact ZT.derive rfl

theorem weighted_step (f : ZB) (t : PTm 2) (q r j x i : PTm n) :
    Γ ⊢[PRAAx] ZT.eq (weighted true f t q r (succ j) x i)
      (weighted true f t q r j x i + factor q r j * weighted false f t q r j x i) := by
  apply ZT.derive
  simp only [weighted,if_true,Bool.false_eq_true,if_false,ZT.toZ_add,ZT.toZ_mul,sum_next,
    factor,entry,scaled,ZT.toZ_ofNat,Q.mk_mul,map_mul]
  ring

theorem total_next (f : ZB) (t : PTm 2) (q r j M x : PTm n) :
    ZT.toZ Γ (total true f t q r (succ j) M x) =
      ZT.toZ Γ (total true f t q r j M x) + ZT.toZ Γ (factor q r j) * ZT.toZ Γ (total false f t q r j M x) := by
  unfold total
  refine SignedSumDifference.sum_step _ _ _ _ _ _ _ _ ?_
  ipra_enter [_hi] using [subst_data,subst_factor]
  apply ZT.derive
  rw [ZT.toZ_add,ZT.toZ_mul,ZT.toZ_eq (weighted_at _ _ _ _ _ _ _ _),
    ZT.toZ_eq (weighted_at _ _ _ _ _ _ _ _),ZT.toZ_eq (weighted_at _ _ _ _ _ _ _ _)]
  exact (ZT.toZ_eq (weighted_step _ _ _ _ _ _ _)).trans (by rw [ZT.toZ_add,ZT.toZ_mul])

theorem total_first (f : ZB) (t : PTm 2) (q r M x : PTm n) :
    ZT.toZ Γ (total true f t q r one M x) = 0 := by
  have e := SignedSumScale.sum_scale (Γ := Γ) (weightedBody true f t) f M x (data q r one x)
    (ZT.ofNat zero) (by
      ipra_enter [_hi] using [subst_data]
      apply ZT.derive
      rw [ZT.toZ_eq (weighted_at _ _ _ _ _ _ _ _)]
      simp [weighted,sum_first])
  simpa [total] using e

#print axioms total_next
#print axioms total_first

end LeanProofs.IPRA.Combinatorics.FrameMoments
