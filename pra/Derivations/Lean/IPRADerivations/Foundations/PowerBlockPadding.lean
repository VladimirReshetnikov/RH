import IPRADerivations.Foundations.PowerBlocks
import IPRADerivations.Core.LogicTactics

/-! # Pad power blocks by zeros or ones

The final entry carries the entire sum or product. The power exponents
and the number of blocks may vary inside the arithmetic model. -/

set_option autoImplicit false
set_option maxHeartbeats 740000
set_option maxRecDepth 7300

namespace LeanProofs.IPRA.Foundations.PowerBlocks

open_ipra
open SequenceProducts
open MasterCertificate (entry subst_entry sequence subst_sequence sequence_decode)
open SequenceComposition (entry_congr)
open LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalFillingKronecker (totalDegree)
open private degreeBody degree_body_at from IPRADerivations.Foundations.KroneckerSubstitution

variable {n : ℕ} {Γ : List (Fm PTm n)}

def padEntry (bit d z : PTm n) := bit*z + monus one bit*d
ipra_subst padEntry

def endBlockBody : PTm 2 :=
  let y := sndT (var 1)
  padEntry (eqb (var 0) (fstT (var 1))) (fstT y) (sndT y)

def endBlock (k d z : PTm n) :=
  sequence endBlockBody (succ k) (pairT k (pairT d z))
ipra_subst endBlock

theorem end_block_at (k d z i : PTm n) (hi : Γ ⊢[PRAAx] le i k) :
    Γ ⊢[PRAAx] entry (endBlock k d z) i ≐ padEntry (eqb i k) d z := by
  refine (sequence_decode _ ((succ_monus_succ _ _).eqTrans hi)).eqTrans ?_
  ipra_eval [endBlockBody,subst_padEntry]

theorem end_block_last (k d z : PTm n) : Γ ⊢[PRAAx] entry (endBlock k d z) k ≐ z := by
  refine (end_block_at _ _ _ _ (le_refl _)).eqTrans ?_
  unfold padEntry
  ipra_rw [eqb_of_eq (.eqRefl k),monus_self]
  ipra_ring

theorem end_block_before (k d z i : PTm n) (hi : Γ ⊢[PRAAx] lt i k) :
    Γ ⊢[PRAAx] entry (endBlock k d z) i ≐ d := by
  refine (end_block_at _ _ _ _ (le_of_lt hi)).eqTrans ?_
  unfold padEntry
  ipra_rw [eqb_of_ne (Common.ne_of_lt hi),monus_zero]
  ipra_ring

theorem series_degree_succ (G i : PTm n) :
    Γ ⊢[PRAAx] totalDegree G (succ i) ≐ totalDegree G i + entry G i := by
  simpa only [totalDegree,degree_body_at] using sum_succ' (Γ := Γ) degreeBody i G

theorem end_block_degree (k z : PTm n) :
    Γ ⊢[PRAAx] totalDegree (endBlock k zero z) (succ k) ≐ z := by
  refine (series_degree_succ _ _).eqTrans
    ((congrAdd ?_ (end_block_last _ _ _)).eqTrans (zero_add _))
  apply sum_zero_of_bounded degreeBody
  ipra_enter [hi] using [subst_endBlock]
  rw [degree_body_at]
  exact end_block_before _ _ _ _ hi

theorem end_block_value (k z : PTm n) :
    Γ ⊢[PRAAx] entryProduct (endBlock k one z) (succ k) ≐ z := by
  refine (entry_product_succ _ _).eqTrans
    ((congrMul ?_ (end_block_last _ _ _)).eqTrans (one_mul _))
  refine Prf.eqTrans ?_ (prod_one k z)
  apply prod_congr_bounded degreeBody (one : PTm 2)
  ipra_enter [hi] using [subst_endBlock]
  rw [degree_body_at]
  simpa [inst2,one,Syn.shift] using end_block_before _ one (Syn.shift z) _ hi

#print axioms end_block_at
#print axioms end_block_last
#print axioms end_block_before
#print axioms series_degree_succ
#print axioms end_block_degree
#print axioms end_block_value

def endListBody : PTm 2 :=
  let x := fstT (var 1)
  let y := sndT (var 1)
  let a := pw (fstT x) (entry (sndT x) (var 0))
  endBlock (pred a) (fstT y) (entry (sndT y) (var 0))

def endList (p J d X i : PTm n) :=
  sequence endListBody i (pairT (pairT p J) (pairT d X))
ipra_subst endList

theorem end_list_at (p J d X i j : PTm n) (hj : Γ ⊢[PRAAx] lt j i) :
    Γ ⊢[PRAAx] entry (endList p J d X i) j ≐ endBlock (pred (pw p (entry J j))) d (entry X j) := by
  refine (sequence_decode _ hj).eqTrans ?_
  ipra_eval [endListBody,subst_endBlock,PTm.subst_pred,subst_entry]

theorem end_list_picked (p J d X i j : PTm n) (hj : Γ ⊢[PRAAx] lt j i) :
    Γ ⊢[PRAAx] entry (entry (endList p J d X i) j) (pred (pw p (entry J j))) ≐ entry X j :=
  (entry_congr (end_list_at _ _ _ _ _ _ hj) (.eqRefl _)).eqTrans (end_block_last _ _ _)

theorem end_list_degree (p J G i : PTm n) (hp : Γ ⊢[PRAAx] le one p) :
    Γ ⊢[PRAAx] totalDegree (blockMap blockGrade p J (endList p J zero G i) i) i ≐ totalDegree G i := by
  apply sum_congr_bounded degreeBody degreeBody
  ipra_enter [hj] with [hp] using [subst_le,subst_blockMap,subst_endList]
  rw [degree_body_at,degree_body_at]
  refine (block_grade_at _ _ _ _ _ hj).eqTrans ?_
  ipra_scope j sh Δ shifting [p,J,G]
  have pos := Common.pos_of_one_le (pw_one_le hp (entry J' j))
  exact (congrAp2 (sumF degreeBody) pos (end_list_at _ _ _ _ _ _ hj)).eqTrans (end_block_degree _ _)

theorem end_list_input (p J Z i : PTm n) (hp : Γ ⊢[PRAAx] le one p) :
    Γ ⊢[PRAAx] entryProduct (blockMap blockProduct p J (endList p J one Z i) i) i ≐ entryProduct Z i := by
  apply prod_congr_bounded degreeBody degreeBody
  ipra_enter [hj] with [hp] using [subst_le,subst_blockMap,subst_endList]
  rw [degree_body_at,degree_body_at]
  refine (block_product_at _ _ _ _ _ hj).eqTrans ?_
  ipra_scope j sh Δ shifting [p,J,Z]
  have pos := Common.pos_of_one_le (pw_one_le hp (entry J' j))
  exact (congrAp2 (prodF degreeBody) pos (end_list_at _ _ _ _ _ _ hj)).eqTrans (end_block_value _ _)

#print axioms end_list_at
#print axioms end_list_picked
#print axioms end_list_degree
#print axioms end_list_input

end LeanProofs.IPRA.Foundations.PowerBlocks
