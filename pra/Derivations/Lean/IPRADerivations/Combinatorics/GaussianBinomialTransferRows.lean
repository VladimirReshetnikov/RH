import IPRADerivations.Combinatorics.GaussianBinomialSymmetry
import IPRADerivations.Combinatorics.FrameMoments.AlternatingTerms
import IPRADerivations.Foundations.PowerStaircase
import IPRADerivations.Foundations.SignedSumDifference
import IPRADerivations.Foundations.SignedSumLemmas

/-! # Signed triangular convolution of Gaussian coefficients

Each increase in the width t removes one geometric factor. The
alternating signs are indexed by the drop i−j along a row. -/

set_option autoImplicit false
set_option maxHeartbeats 700000

namespace LeanProofs.IPRA.Combinatorics.GaussianBinomial

open_ipra exports
open LeanProofs.IPRA.Foundations
open PowerStaircase (staircase subst_staircase)
open FrameMoments (sign subst_sign sign_zero sign_succ)

variable {n : ℕ} {Γ : List (Fm PTm n)} {q i j : PTm n}

def transferTerm (q a t i j : PTm n) :=
  sign (monus i j) * ZT.ofNat (multichoose q t (monus i j) * staircase q j * qBinom q a j)

def transferArgs (q a t i : PTm n) := pairT (pairT q a) (pairT t i)

def transferBody : ZB :=
  let v := transferTerm (fstT (fstT (var 1))) (sndT (fstT (var 1)))
    (fstT (sndT (var 1))) (sndT (sndT (var 1))) (var 0)
  ⟨v.pos,v.neg⟩

def transferSum (q a t i : PTm n) := transferBody.sum (succ i) (transferArgs q a t i)

ipra_subst transferTerm [ZT.subst_mul,ZT.subst_ofNat,subst_sign,subst_multichoose,
  subst_staircase,subst_qBinom]
ipra_subst transferArgs
ipra_subst transferSum [ZB.subst_sum,subst_transferArgs]

theorem transferBody_at (q a t i j : PTm n) :
    Γ ⊢[PRAAx] ZT.eq (transferBody.val j (transferArgs q a t i)) (transferTerm q a t i j) := by
  change Γ ⊢[PRAAx] ZT.eq ((transferTerm (fstT (fstT (var 1))) (sndT (fstT (var 1)))
    (fstT (sndT (var 1))) (sndT (sndT (var 1))) (var 0)).subst ![j,transferArgs q a t i]) _
  simp only [subst_transferTerm,subst_fstT,subst_sndT,Syn.subst_var,Matrix.cons_val_zero,Matrix.cons_val_one]
  unfold transferArgs
  ipra_rw [fst_pair,snd_pair,fst_pair,snd_pair,fst_pair,snd_pair] using [ZT.subst_eq,subst_transferTerm]
  exact ZT.derive rfl

-- Rewriting under a signed operation can expose its two projections.
private theorem repack (x : ZT n) : (⟨x.pos,x.neg⟩ : ZT n) = x := rfl

theorem transferTerm_step (hq : Γ ⊢[PRAAx] le two q) (a t : PTm n) (hj : Γ ⊢[PRAAx] le j i) :
    Γ ⊢[PRAAx] ZT.eq (transferTerm q a t (succ i) j)
      (transferTerm q a (succ t) (succ i) j + ZT.ofNat (pw q t) * transferTerm q a (succ t) i j) := by
  unfold transferTerm
  ipra_rw [Common.monus_succ_of_le hj] using [ZT.subst_eq,ZT.subst_add,ZT.subst_mul,
    ZT.subst_ofNat,subst_sign,subst_multichoose]
  apply ZT.derive
  simp only [repack,ZT.toZ_add,ZT.toZ_mul,ZT.toZ_ofNat,sign_succ,natEq (multichoose_step hq t (monus i j)),
    Q.mk_add,Q.mk_mul,map_add,map_mul]
  ring

theorem transferTerm_diag (hq : Γ ⊢[PRAAx] le two q) (a t i : PTm n) :
    Γ ⊢[PRAAx] ZT.eq (transferTerm q a t i i) (ZT.ofNat (staircase q i * qBinom q a i)) := by
  unfold transferTerm
  ipra_rw [monus_self,multichoose_zero hq] using [ZT.subst_eq,ZT.subst_mul,ZT.subst_ofNat,
    subst_sign,subst_multichoose]
  apply ZT.derive
  simp [repack,sign_zero]

private theorem transfer_last (hq : Γ ⊢[PRAAx] le two q) (a t i : PTm n) :
    ZT.toZ Γ (transferSum q a t i) = ZT.toZ Γ (transferBody.sum i (transferArgs q a t i)) +
      ZT.toZ Γ (ZT.ofNat (staircase q i * qBinom q a i)) := by
  unfold transferSum
  rw [ZB.toZ_sum_succ,ZT.toZ_eq (transferBody_at _ _ _ _ _),ZT.toZ_eq (transferTerm_diag hq _ _ _)]

theorem transfer_width_zero (hq : Γ ⊢[PRAAx] le two q) (a i : PTm n) :
    ZT.toZ Γ (transferSum q a zero i) = ZT.toZ Γ (ZT.ofNat (staircase q i * qBinom q a i)) := by
  rw [transfer_last hq]
  refine (congrArg (· + _) (ZB.toZ_sum_zero_of_all _ _ _ ?_)).trans (_root_.zero_add _)
  ipra_enter [hj] using [subst_transferArgs]
  apply ZT.derive
  rw [ZT.toZ_eq (transferBody_at _ _ _ _ _)]
  have z := multichoose_empty (Syn.subst (fun u => var u.succ) q) (Common.one_le_monus_of_lt _ _ hj)
  simp [transferTerm,natEq z]

theorem transfer_index_zero (hq : Γ ⊢[PRAAx] le two q) (a t : PTm n) :
    ZT.toZ Γ (transferSum q a t zero) = ZT.toZ Γ (ZT.ofNat (staircase q zero * qBinom q a zero)) := by
  rw [transfer_last hq,ZB.toZ_sum_zero,_root_.zero_add]

private theorem transfer_strip (hq : Γ ⊢[PRAAx] le two q) (a t i : PTm n) :
    ZT.toZ Γ (transferBody.sum (succ i) (transferArgs q a t (succ i))) =
      ZT.toZ Γ (transferBody.sum (succ i) (transferArgs q a (succ t) (succ i))) +
      ZT.toZ Γ (ZT.ofNat (pw q t)) * ZT.toZ Γ (transferSum q a (succ t) i) := by
  unfold transferSum
  refine SignedSumDifference.sum_step _ _ _ _ _ _ _ _ ?_
  ipra_enter [hj] with [hq] using [subst_transferArgs,ZT.subst_ofNat]
  apply ZT.derive
  rw [ZT.toZ_add,ZT.toZ_mul,ZT.toZ_eq (transferBody_at _ _ _ _ _),
    ZT.toZ_eq (transferBody_at _ _ _ _ _),ZT.toZ_eq (transferBody_at _ _ _ _ _)]
  exact (ZT.toZ_eq (transferTerm_step hq _ _ (Order.le_of_lt_succ hj))).trans
    (by rw [ZT.toZ_add,ZT.toZ_mul])

theorem transfer_row_step (hq : Γ ⊢[PRAAx] le two q) (a t i : PTm n) :
    ZT.toZ Γ (transferSum q a t (succ i)) =
      ZT.toZ Γ (transferSum q a (succ t) (succ i)) +
      ZT.toZ Γ (ZT.ofNat (pw q t)) * ZT.toZ Γ (transferSum q a (succ t) i) := by
  rw [transfer_last hq a t, transfer_last hq a (succ t), transfer_strip hq]
  ring

#print axioms transferBody_at
#print axioms transfer_row_step

end LeanProofs.IPRA.Combinatorics.GaussianBinomial
