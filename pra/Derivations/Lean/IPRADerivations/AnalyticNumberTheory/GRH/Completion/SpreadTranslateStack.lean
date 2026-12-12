import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadTranslateTuple
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadPivotExtension
import IPRADerivations.Core.BlockSum

/-! The original Gaussian-rational matrix of a tuple of translates.
The fixed body reads the target coordinate, the restricted domain
coordinate and the pair of the translate index and external data.
Adding a translate keeps every old column, and the last s columns
are exactly its entries. -/

set_option autoImplicit false
set_option maxHeartbeats 480000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadTranslateStack

open_ipra
open LeanProofs.IPRA.Analysis
open GaussianPolynomialDeterminantTerms (cell subst_cell)
open GaussianRationalFiberVandermonde (table subst_table table_length table_row_length table_lookup)
open GaussianRationalRowElimination (shape)
open GaussianRationalRankNullityCriterion (rank rank_zero subst_rank)
open GaussianRationalRankRowBound (rank_le_rows)
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry)
open LeanProofs.IPRA.Foundations.SequenceComposition (length subst_length empty_length entry_congr)
open SpreadTranslateTuple (push subst_push labels subst_labels nil size earlier last)
open SpreadPivotPrefix (samePrefix sameRow subst_sameRow)
open SpreadPivotExtension (freeCount extension)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def width (c s : PTm n) := length (labels c)*s

def column (f : PTm 3) (r j c s y : PTm n) :=
  inst3 f r (rem j s) (pairT (entry (labels c) (quo j s)) y)

private def body (f : PTm 3) : PTm 3 :=
  column f (var 0) (var 1) (fstT (var 2)) (fstT (sndT (var 2))) (sndT (sndT (var 2)))

def stack (f : PTm 3) (c v s y : PTm n) :=
  table (body f) v (width c s) (pairT c (pairT s y))

ipra_subst width
ipra_subst column
ipra_subst stack

theorem shape_stack (f : PTm 3) (c v s y : PTm n) :
    Γ ⊢[PRAAx] shape (stack f c v s y) v (width c s) := by
  unfold stack
  refine .andI (table_length _ _ _ _) ?_
  ipra_enter [hr] using [subst_table,subst_width]
  exact table_row_length _ _ _ _ _ hr

theorem read (f : PTm 3) (c v s y r j : PTm n)
    (hr : Γ ⊢[PRAAx] lt r v) (hj : Γ ⊢[PRAAx] lt j (width c s)) :
    Γ ⊢[PRAAx] cell (stack f c v s y) r j ≐ column f r j c s y := by
  refine (table_lookup (body f) v _ _ r j hr hj).eqTrans ?_
  simp only [body,subst_column,subst_fstT,subst_sndT,Syn.subst_var,Matrix.cons_val_zero,
    Matrix.cons_val_one,Matrix.cons_val_two,Matrix.head_cons,Matrix.tail_cons]
  ipra_congr (column f (var 0) (var 1) (var 2) (var 3) (var 4) : PTm 5)
    with [.eqRefl r,.eqRefl j,fst_pair _ _,(snd_pair _ _).fstE,(snd_pair _ _).sndE]

theorem grow (c g s : PTm n) :
    Γ ⊢[PRAAx] width (push c g) s ≐ width c s+s :=
  (congrMul (size c g) (.eqRefl s)).eqTrans (succ_mul _ _)

theorem previous (f : PTm 3) (c g v s y r j : PTm n)
    (hs : Γ ⊢[PRAAx] le one s)
    (hr : Γ ⊢[PRAAx] lt r v) (hj : Γ ⊢[PRAAx] lt j (width c s)) :
    Γ ⊢[PRAAx] cell (stack f c v s y) r j ≐ cell (stack f (push c g) v s y) r j := by
  have hk := Division.quo_lt_of_lt_mul (Common.pos_of_one_le hs)
    (lt_congr (.eqRefl j) (mul_comm (length (labels c)) s) hj)
  have hj' := lt_congr (.eqRefl j) (grow c g s).eqSymm (lt_of_lt_of_le hj (le_add_right _ _))
  exact (read _ _ _ _ _ _ _ hr hj).eqTrans ((congrInst3 f (.eqRefl _) (.eqRefl _)
    (congrPairT (earlier _ g _ hk).eqSymm (.eqRefl _))).eqTrans
      (read _ _ _ _ _ _ _ hr hj').eqSymm)

theorem appended (f : PTm 3) (c g v s y r j : PTm n)
    (hs : Γ ⊢[PRAAx] le one s) (hr : Γ ⊢[PRAAx] lt r v) (hj : Γ ⊢[PRAAx] lt j s) :
    Γ ⊢[PRAAx] cell (stack f (push c g) v s y) r (width c s+j) ≐
      inst3 f r j (pairT g y) := by
  have slot := BlockSum.qr_block (i := length (labels c)) (Common.pos_of_one_le hs) hj
  have hj' : Γ ⊢[PRAAx] lt (width c s+j) (width (push c g) s) := by
    ipra_rw [grow c g s]
    ipra_le sl hj
  exact (read _ _ _ _ _ _ _ hr hj').eqTrans
    (congrInst3 f (.eqRefl _) slot.andE₂ (congrPairT
      ((entry_congr (.eqRefl _) slot.andE₁).eqTrans (last c g)) (.eqRefl _)))

theorem keep (f : PTm 3) (c g v s y : PTm n) (hs : Γ ⊢[PRAAx] le one s) :
    Γ ⊢[PRAAx] samePrefix (stack f c v s y) (stack f (push c g) v s y) v (width c s) := by
  unfold samePrefix
  ipra_enter [hr] with [hs] using [subst_stack,subst_push,subst_sameRow,subst_width]
  unfold sameRow
  ipra_enter [hj] with [hs,hr] using [subst_stack,subst_push,subst_cell,subst_width]
  exact previous f _ _ _ _ _ _ _ hs hr hj

def spanRank (f : PTm 3) (c v s y : PTm n) :=
  rank (stack f c v s y) v (width c s)

def preimage (f : PTm 3) (c g v s y : PTm n) :=
  freeCount (stack f (push c g) v s y) v (width c s) s

ipra_subst spanRank
ipra_subst preimage [SpreadPivotExtension.subst_freeCount]

theorem start (f : PTm 3) (v s y : PTm n) :
    Γ ⊢[PRAAx] spanRank f zero v s y ≐ zero := by
  have width_zero : Γ ⊢[PRAAx] width zero s ≐ zero :=
    (congrMul ((congrFst nil).eqTrans empty_length) (.eqRefl _)).eqTrans (zero_mul _)
  unfold spanRank
  ipra_rw [width_zero] using [subst_rank]
  exact rank_zero _ _

theorem bound (f : PTm 3) (c v s y : PTm n) :
    Γ ⊢[PRAAx] le (spanRank f c v s y) v := rank_le_rows _ _ _

theorem update (f : PTm 3) (c g v s y : PTm n) (hs : Γ ⊢[PRAAx] le one s) :
    Γ ⊢[PRAAx] le (spanRank f c v s y) (spanRank f (push c g) v s y) ⋏
      (spanRank f (push c g) v s y+preimage f c g v s y ≐ spanRank f c v s y+s) := by
  unfold spanRank
  ipra_rw [grow c g s] using [subst_rank]
  exact extension _ _ _ _ _ (keep f c g v s y hs)

#print axioms appended
#print axioms update

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadTranslateStack
