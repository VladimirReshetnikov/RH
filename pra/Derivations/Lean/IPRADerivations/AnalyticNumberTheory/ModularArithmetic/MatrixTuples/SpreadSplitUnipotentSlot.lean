import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.MatrixTuples.SpreadSplitUnipotentCells
import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.MatrixTuples.SpreadSplitDiagonalSupport

/-! # The unipotent filter is the support of the block lookup

Reading the strict upper blocks from a tuple of the prescribed shape
recovers its unique parameter. The affine layout restores the other
entries from the identity. -/

set_option autoImplicit false
set_option maxHeartbeats 930000
set_option maxRecDepth 23000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadSplit.Bessel.Rows

open_ipra exports
open LeanProofs.IPRA.Combinatorics.WeightedTests.ResiduePivot.Coded
open SpreadDualVolume (dimension upper subst_dimension subst_upper)
open SpreadSingular (cell volume affine subst_cell subst_affine add_cell identity_cell
  cells_ext cellsAgree add_lt)
open SpreadSplit.Dilation (block read slot subst_block subst_read subst_slot at_slot)

variable {n : ℕ} {Γ : List (Fm PTm n)} {q r k f i j l u x g : PTm n}

theorem pure_image (hq : Γ ⊢[PRAAx] le two q)
    (hu : Γ ⊢[PRAAx] lt u (pw q (upper r k*f))) :
    Γ ⊢[PRAAx] pureWord q r k f (affine q (dimension r k) f (block q r k f u)) := by
  dsimp only [pureWord]
  ipra_enter [] with [hq,hu] using [subst_upper,subst_dimension,subst_affine,subst_block]
  ipra_enter [] with [hq,hu] using [subst_upper,subst_dimension,subst_affine,subst_block]
  ipra_enter [hl,hi,hj,e] with [hq,hu] using [subst_upper,subst_dimension,subst_affine,subst_block]
  have blank := (layout_cell blockDigits _ _ _ _ _ _ _ _ hq hl hi hj).eqTrans
    (coef_high_zero (le_trans Common.one_le_two hq) hu (outside_block _ _ _ _ _ _ e))
  refine (add_cell _ _ _ _ _ _ _ _ hq hl hi hj).eqTrans ?_
  refine (congrAp2 remF ((congrAdd (.eqRefl _) blank).eqTrans (add_zero _)) (.eqRefl _)).eqTrans ?_
  exact (Euler.rem_small hq (Euler.rem_lt hq _)).eqTrans (identity_cell _ _ _ _ _ _ hq hl hi hj)

private theorem recover_entry (hq : Γ ⊢[PRAAx] le two q)
    (a : Γ ⊢[PRAAx] pureWord q r k f x) (hl : Γ ⊢[PRAAx] lt l f)
    (hi : Γ ⊢[PRAAx] lt i (dimension r k)) (hj : Γ ⊢[PRAAx] lt j (dimension r k)) :
    let d := dimension r k
    Γ ⊢[PRAAx] cell q d (affine q d f (block q r k f (read q r k f x))) l i j ≐
      cell q d x l i j := by
  intro d
  ipra_cases (eq_or_ne (blockIndex r k i j) (upper r k)) as [stop,free] with [hq,a,hl,hi,hj]
  · have low : _ ⊢[PRAAx] lt (read q r k f x) (pw q (upper r k*f)) := SpreadKrylov.below _ _ _ _ hq
    exact (pure_cell (pure_image hq low) hl hi hj stop).eqTrans (pure_cell a hl hi hj stop).eqSymm
  have step := strict_of_ne free
  have low := lt_congr (block_digit r k f l i j).eqSymm (.eqRefl _)
    (Order.mul_add_lt_mul (strict_lt hj step) hl)
  have v := (layout_cell blockDigits q d f (read q r k f x) (blockParams r k f) l i j hq hl hi hj).eqTrans
    (return_cell _ _ _ _ _ _ _ _ _ _ hq (block_return _ _ _ _ _ _ hl hj) low)
  have z := (identity_cell _ _ _ _ _ _ hq hl hi hj).eqTrans (eqb_zero_of_lt step.andE₁)
  refine (add_cell _ _ _ _ _ _ _ _ hq hl hi hj).eqTrans ?_
  exact (congrAp2 remF ((congrAdd z v).eqTrans (zero_add _)) (.eqRefl _)).eqTrans
    (Euler.rem_small hq (Euler.rem_lt hq _))

theorem pure_reconstruct (hq : Γ ⊢[PRAAx] le two q)
    (hx : Γ ⊢[PRAAx] lt x (volume q (dimension r k) f))
    (a : Γ ⊢[PRAAx] pureWord q r k f x) :
    Γ ⊢[PRAAx] affine q (dimension r k) f (block q r k f (read q r k f x)) ≐ x := by
  have hd : Γ ⊢[PRAAx] le one (dimension r k) := by ipra_le! using [dimension]
  refine cells_ext hq hd (add_lt _ _ _ _ _ hq hd) hx ?_
  unfold cellsAgree
  ipra_enter [] with [hq,a] using [subst_dimension,subst_affine,subst_block,subst_read,subst_pureWord]
  ipra_enter [] with [hq,a] using [subst_dimension,subst_affine,subst_block,subst_read,subst_pureWord]
  ipra_enter [hl,hi,hj] with [hq,a] using [subst_cell,subst_dimension,subst_affine,subst_block,
    subst_read,subst_pureWord]
  exact recover_entry hq a hl hi hj

theorem slot_of_word (hq : Γ ⊢[PRAAx] le two q)
    (hx : Γ ⊢[PRAAx] lt x (volume q (dimension r k) f))
    (a : Γ ⊢[PRAAx] pureWord q r k f x) :
    Γ ⊢[PRAAx] slot q r k f x ≐ read q r k f x := by
  have low : Γ ⊢[PRAAx] lt (read q r k f x) (pw q (upper r k*f)) := SpreadKrylov.below _ _ _ _ hq
  have e : Γ ⊢[PRAAx] slot q r k f x ≐
      slot q r k f (affine q (dimension r k) f (block q r k f (read q r k f x))) := by
    ipra_rw [pure_reconstruct hq hx a] using [subst_slot]
  exact e.eqTrans (locate_image _ _ _ _ _ _ _ _ hq (block_addresses _ _ _) low)

theorem slot_of_pure (hq : Γ ⊢[PRAAx] le two q)
    (hg : Γ ⊢[PRAAx] lt g (Tuple.total q (dimension r k) f))
    (a : Γ ⊢[PRAAx] pure q r k f g) :
    Γ ⊢[PRAAx] lt (slot q r k f (Tuple.code q (dimension r k) f g)) (pw q (upper r k*f)) := by
  have b := lt_congr (.eqRefl _) (Tuple.limit_flat _ _ _) (Tuple.code_valid hg).andE₁
  exact lt_congr (slot_of_word hq b (word_of_pure hq a)).eqSymm (.eqRefl _)
    (SpreadKrylov.below _ _ _ _ hq)

theorem pure_of_slot (hq : Γ ⊢[PRAAx] le two q)
    (v : Γ ⊢[PRAAx] lt (slot q r k f (Tuple.code q (dimension r k) f g)) (pw q (upper r k*f))) :
    Γ ⊢[PRAAx] pure q r k f g := by
  apply pure_of_word hq
  have w := pure_image hq v
  ipra_rw [at_slot _ _ _ _ _ v] at w using [subst_pureWord]
  exact w

theorem pure_iff_slot (hq : Γ ⊢[PRAAx] le two q)
    (hg : Γ ⊢[PRAAx] lt g (Tuple.total q (dimension r k) f)) :
    Γ ⊢[PRAAx] Fm.iff (pure q r k f g)
      (lt (slot q r k f (Tuple.code q (dimension r k) f g)) (pw q (upper r k*f))) :=
  .andI (.impI (slot_of_pure hq.wk hg.wk .hyp0)) (.impI (pure_of_slot hq.wk .hyp0))

#print axioms pure_reconstruct
#print axioms slot_of_word
#print axioms pure_iff_slot

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadSplit.Bessel.Rows
