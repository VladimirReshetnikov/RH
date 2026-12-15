import IPRADerivations.Foundations.SequenceProducts
import IPRADerivations.Core.SumOrder
import IPRADerivations.Core.EvalTactics

/-! # Blocks of length p raised to a variable exponent

Select the last entry of each block and separate the product over
the remaining prefixes. All bounds hold for every positive base. -/

set_option autoImplicit false
set_option maxHeartbeats 1600000
set_option maxRecDepth 7000

namespace LeanProofs.IPRA.Foundations.PowerBlocks

open_ipra
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry)
open private degreeBody degree_body_at from IPRADerivations.Foundations.KroneckerSubstitution
open LeanProofs.IPRA.Foundations.MasterCertificate (sequence subst_sequence sequence_decode)
open LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalFillingKronecker (totalDegree)
open SequenceProducts

variable {n : ℕ} {Γ : List (Fm PTm n)}

def blockMapBody (f : PTm 2) : PTm 2 :=
  let p := fstT (var 1)
  let J := fstT (sndT (var 1))
  let X := sndT (sndT (var 1))
  inst2 f (pw p (entry J (var 0))) (entry X (var 0))

def blockMap (f : PTm 2) (p J X m : PTm n) :=
  sequence (blockMapBody f) m (pairT p (pairT J X))
ipra_subst blockMap

def blockLast : PTm 2 := entry (var 1) (pred (var 0))
def blockPrefix : PTm 2 := entryProduct (var 1) (pred (var 0))
def blockProduct : PTm 2 := entryProduct (var 1) (var 0)
def blockGrade : PTm 2 := totalDegree (var 1) (var 0)

theorem block_map_at (f : PTm 2) (p J X m i : PTm n) (hi : Γ ⊢[PRAAx] lt i m) :
    Γ ⊢[PRAAx] entry (blockMap f p J X m) i ≐ inst2 f (pw p (entry J i)) (entry X i) := by
  refine (sequence_decode (blockMapBody f) hi).eqTrans ?_
  unfold blockMapBody
  rw [inst2]
  simp only [subst_inst2,pw,subst_ap2,subst_entry,subst_fstT,subst_sndT,Syn.subst_var,
    Matrix.cons_val_zero,Matrix.cons_val_one]
  ipra_rw [fst_pair,snd_pair,fst_pair,snd_pair] using [subst_inst2,subst_entry]

theorem block_last_at (p J X m i : PTm n) (hi : Γ ⊢[PRAAx] lt i m) :
    Γ ⊢[PRAAx] entry (blockMap blockLast p J X m) i ≐
      entry (entry X i) (pred (pw p (entry J i))) := by
  simpa only [blockLast,inst2,subst_entry,PTm.subst_pred,Syn.subst_var,Matrix.cons_val_one,
    Matrix.cons_val_zero] using block_map_at blockLast p J X m i hi

theorem block_last_lt (p j : PTm n) (hp : Γ ⊢[PRAAx] le one p) :
    Γ ⊢[PRAAx] lt (pred (pw p j)) (pw p j) :=
  le_congr (Common.pos_of_one_le (pw_one_le hp j))
    (.eqRefl _) (le_refl _)

theorem block_product_at (p J X m i : PTm n) (hi : Γ ⊢[PRAAx] lt i m) :
    Γ ⊢[PRAAx] entry (blockMap blockProduct p J X m) i ≐ entryProduct (entry X i) (pw p (entry J i)) := by
  simpa only [blockProduct,inst2,subst_entryProduct,Syn.subst_var,Matrix.cons_val_one,Matrix.cons_val_zero]
    using block_map_at blockProduct p J X m i hi

theorem block_prefix_at (p J X m i : PTm n) (hi : Γ ⊢[PRAAx] lt i m) :
    Γ ⊢[PRAAx] entry (blockMap blockPrefix p J X m) i ≐ entryProduct (entry X i) (pred (pw p (entry J i))) := by
  simpa only [blockPrefix,inst2,subst_entryProduct,PTm.subst_pred,Syn.subst_var,Matrix.cons_val_one,
    Matrix.cons_val_zero] using block_map_at blockPrefix p J X m i hi

theorem block_grade_at (p J A m i : PTm n) (hi : Γ ⊢[PRAAx] lt i m) :
    Γ ⊢[PRAAx] entry (blockMap blockGrade p J A m) i ≐ totalDegree (entry A i) (pw p (entry J i)) := by
  simpa only [blockGrade,inst2,totalDegree,subst_ap2,Syn.subst_var,Matrix.cons_val_one,Matrix.cons_val_zero]
    using block_map_at blockGrade p J A m i hi

theorem block_factor (p J X m i : PTm n) (hp : Γ ⊢[PRAAx] le one p) (hi : Γ ⊢[PRAAx] lt i m) :
    Γ ⊢[PRAAx] entry (blockMap blockProduct p J X m) i ≐
      entry (blockMap blockPrefix p J X m) i * entry (blockMap blockLast p J X m) i := by
  refine (block_product_at _ _ _ _ _ hi).eqTrans (Prf.eqTrans ?_
    (congrMul (block_prefix_at _ _ _ _ _ hi) (block_last_at _ _ _ _ _ hi)).eqSymm)
  have size := Common.pos_of_one_le (pw_one_le hp (entry J i))
  unfold entryProduct
  exact (congrAp2 (prodF degreeBody) size (.eqRefl _)).eqTrans (entry_product_succ _ _)

theorem block_grade_le (p J A m i : PTm n) (hp : Γ ⊢[PRAAx] le one p) (hi : Γ ⊢[PRAAx] lt i m) :
    Γ ⊢[PRAAx] le (entry (blockMap blockLast p J A m) i) (entry (blockMap blockGrade p J A m) i) := by
  refine le_congr (block_last_at _ _ _ _ _ hi).eqSymm (block_grade_at _ _ _ _ _ hi).eqSymm ?_
  simpa only [degree_body_at,totalDegree] using term_le_sum degreeBody (x := entry A i) (block_last_lt p (entry J i) hp)

theorem block_product (p J X m : PTm n) (hp : Γ ⊢[PRAAx] le one p) :
    Γ ⊢[PRAAx] entryProduct (blockMap blockProduct p J X m) m ≐
      entryProduct (blockMap blockPrefix p J X m) m * entryProduct (blockMap blockLast p J X m) m := by
  apply entry_product_mul
  ipra_enter [hi] with [hp] using [subst_blockMap,pw]
  exact block_factor _ _ _ _ _ hp hi

theorem block_grade_sum (p J A m : PTm n) (hp : Γ ⊢[PRAAx] le one p) :
    Γ ⊢[PRAAx] le (totalDegree (blockMap blockLast p J A m) m)
      (totalDegree (blockMap blockGrade p J A m) m) := by
  apply sum_le_params degreeBody degreeBody
  ipra_enter [hi] with [hp] using [subst_blockMap,pw]
  rw [degree_body_at,degree_body_at]
  exact block_grade_le _ _ _ _ _ hp hi

theorem block_entry_nonzero (p J X m i v : PTm n)
    (live : Γ ⊢[PRAAx] neg (entryProduct (blockMap blockProduct p J X m) m ≐ zero))
    (hi : Γ ⊢[PRAAx] lt i m) (hv : Γ ⊢[PRAAx] lt v (pw p (entry J i))) :
    Γ ⊢[PRAAx] neg (entry (entry X i) v ≐ zero) := by
  have h := entry_nonzero _ _ _ live hi
  refine entry_nonzero _ _ _ ?_ hv
  exact .impI (h.wk.impE ((block_product_at _ _ _ _ _ hi.wk).eqTrans Prf.hyp0))

#print axioms block_map_at
#print axioms block_last_at
#print axioms block_last_lt
#print axioms block_product_at
#print axioms block_prefix_at
#print axioms block_grade_at
#print axioms block_factor
#print axioms block_grade_le
#print axioms block_product
#print axioms block_grade_sum
#print axioms block_entry_nonzero

end LeanProofs.IPRA.Foundations.PowerBlocks
