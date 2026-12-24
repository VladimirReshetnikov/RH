import IPRADerivations.Foundations.GeneratedModels.BoxCode
import IPRADerivations.Core.Pairing

/-! # Encoding two rectangular arrays in a bounded word -/

set_option autoImplicit false
set_option maxRecDepth 12000
set_option maxHeartbeats 1800000

namespace LeanProofs.IPRA.Foundations.GeneratedModels

open_ipra
open LeanProofs.IPRA.Probability.ProductPower (dg)

variable {m : ℕ} {Γ : List (Fm PTm m)}

def boxPairLimit {n : ℕ} (k q b : PTm n) :=
  let L := pw b (k*q)
  succ (pairT L L)

ipra_subst boxPairLimit [pw,subst_ap2,subst_pairT,PTm.subst_succ,PTm.subst_mul]

def boxPairCode (A B : PTm 3) (n q b z : PTm m) :=
  pairT (boxCode A n q b z) (boxCode B n q b z)

def digitBox (q b w : PTm 1) : PTm 3 :=
  let up (s : PTm 1) : PTm 3 := inst1 s (var 2)
  dg (up b) (var 0 * up q + var 1) (up w)

theorem digitBox_at (q b w i j : PTm 1) :
    inst3 (digitBox q b w) i j (var 0) = dg b (i*q+j) w := by
  change Syn.subst ![i,j,var 0] (digitBox q b w) = _
  simp only [digitBox,dg,rem,quo,pw,subst_ap2,PTm.subst_add,PTm.subst_mul,
    subst_inst1,Syn.subst_var,Matrix.cons_val_zero,Matrix.cons_val_one,
    Matrix.cons_val_two,Matrix.head_cons,Matrix.tail_cons,inst1_var]

theorem boxPairCode_lt (A B : PTm 3) (n q z : PTm m) {b : PTm m}
    (hb : Γ ⊢[PRAAx] b ≐ succ (pred b)) :
    Γ ⊢[PRAAx] lt (boxPairCode A B n q b z) (boxPairLimit n q b) :=
  Order.lt_succ_of_le (pairT_mono (le_of_lt (boxCode_lt A n q z hb))
    (le_of_lt (boxCode_lt B n q z hb)))

theorem digitBox_read {Γ' : List (Fm PTm 1)} (A : PTm 3) {n q b z i j w : PTm 1}
    (hb : Γ' ⊢[PRAAx] b ≐ succ (pred b))
    (hi : Γ' ⊢[PRAAx] lt i n) (hj : Γ' ⊢[PRAAx] lt j q)
    (h : Γ' ⊢[PRAAx] lt (inst3 A i j z) b)
    (hw : Γ' ⊢[PRAAx] w ≐ boxCode A n q b z) :
    Γ' ⊢[PRAAx] inst3 (digitBox q b w) i j (var 0) ≐ inst3 A i j z := by
  rw [digitBox_at]
  exact (congrAp2 remF (congrAp2 quoF hw (.eqRefl _)) (.eqRefl _)).eqTrans
    (boxCode_at A hb hi hj h)

#print axioms subst_boxPairLimit

#print axioms digitBox_at
#print axioms boxPairCode_lt
#print axioms digitBox_read

end LeanProofs.IPRA.Foundations.GeneratedModels
