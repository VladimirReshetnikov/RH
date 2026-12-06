import IPRADerivations.AnalyticNumberTheory.GRH.HeckeColength.Residue.HeckeColengthResidueMinorProducts
import IPRADerivations.AnalyticNumberTheory.GRH.HeckeColength.Residue.HeckeColengthResidueMinorGrouping
import IPRADerivations.Core.BlockSum

/-!
# The residue determinant has one live block at a cleared column

Every other block is zero because its permutation assigns the
cleared column to another row. The surviving terms are in the same
rank order as the column-deleted smaller determinant.
-/

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.HeckeColengthResidueMinorBlock

open_ipra exports
open LeanProofs.IPRA.BlockSum (blkB blk_at block_sum)
open LeanProofs.IPRA.Analysis.GaussianPolynomialDeterminant (wordCode)
open LeanProofs.IPRA.Analysis.GaussianPolynomialDeterminantTerms (cell subst_cell)
open LeanProofs.IPRA.Analysis.GaussianScalarDeterminantLastRowGrouping (reorderedBody reordered_body_at)
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry)
open LeanProofs.IPRA.Foundations.RuntimePermutationPacking
  (grid subst_grid column minorRank unpackRank subst_unpackRank column_bound minor_rank_bound)
open LeanProofs.IPRA.Foundations.RuntimePermutationWords (count subst_count words_nonempty digit digit_bound)
open LeanProofs.IPRA.Foundations.RuntimeWordAppend (divide_spec)
open HeckeColengthResidueDeterminant
  (productTerm product_term_zero_at residueDeterminant signedResidueTerm subst_signedResidueTerm residue_determinant_as_signed_sum_at)
open HeckeColengthResidueMinorProducts (residue_other_minor_block_zero)
open HeckeColengthResidueMinorGrouping (outsideMinorBlock natural_sum_grouped natural_sum_only_minor_block)
open TerminalJetResidueProducts (zeroCoordinates subst_zeroCoordinates zero_coordinates_at rem_sum_factor)

set_option autoImplicit false
set_option maxHeartbeats 500000

variable {k : ℕ} {Γ : List (Fm PTm k)}

/-- The chosen column is zero in every row before the last row. -/
def clearedBeforeLastRow (A m c D : PTm k) : Fm PTm k :=
  .all (lt (var 0) (Syn.shift m) ⟶ zeroCoordinates (cell (Syn.shift A) (var 0) (Syn.shift c)) (Syn.shift D))

ipra_subst clearedBeforeLastRow [subst_zeroCoordinates, subst_cell, Syn.subst_shift, Syn.shift_subst]

/-- A column zero in every live row annihilates the actual residue
determinant, without any multiplicative tensor hypotheses. -/
theorem residue_determinant_zero_of_zero_column (q T D U A m c l : PTm k)
    (hc : Γ ⊢[PRAAx] lt c m) (hl : Γ ⊢[PRAAx] lt l D)
    (cleared : Γ ⊢[PRAAx] clearedBeforeLastRow A m c D) :
    Γ ⊢[PRAAx] entry (residueDeterminant q T D U A m) l ≐ zero := by
  let f : PTm 2 := zero
  have read : Γ ⊢[PRAAx] entry (residueDeterminant q T D U A m) l ≐ rem (ap2 (sumF f) (count m) zero) q := by
    refine residue_determinant_as_signed_sum_at f q T D U A m l zero hl ?_
    ipra_enter [hs] with [hc, hl, cleared] using [f, inst2]
    let m' := subst (fun i => var i.succ) m
    let c' := subst (fun i => var i.succ) c
    refine ((congrMul (.eqRefl _) (zero_coordinates_at _ _ _ (product_term_zero_at _ _ _ _ _ _ (var 0) c' hc
      (by ipra_elim cleared at (digit m' (wordCode m' (var 0)) c') with [digit_bound m' (wordCode m' (var 0)) c' hc] using [clearedBeforeLastRow]))
      hl)).eqTrans (mul_zero _)).eqSymm
  exact read.eqTrans ((congrAp2 remF (sum_zeroB (count m) zero) (.eqRefl q)).eqTrans (rem_zero q))

private def termData (q T D U A n l : PTm k) : PTm k := pairVector 6 ![q,T,D,U,A,n,l]

ipra_subst termData [pairVector, subst_pairT]

private abbrev field (x : PTm k) (i : Fin 7) : PTm k := pairVectorField 6 x i

private theorem field_at (q T D U A n l : PTm k) (i : Fin 7) :
    Γ ⊢[PRAAx] field (termData q T D U A n l) i ≐ ![q,T,D,U,A,n,l] i :=
  pairVectorField_eq 6 ![q,T,D,U,A,n,l] (.eqRefl _) i

private def determinantBody : PTm 2 :=
  signedResidueTerm (field (var 1) 0) (field (var 1) 1) (field (var 1) 2)
    (field (var 1) 3) (field (var 1) 4) (field (var 1) 5) (var 0) (field (var 1) 6)

private theorem determinant_body_at (q T D U A n l r : PTm k) :
    Γ ⊢[PRAAx] inst2 determinantBody r (termData q T D U A n l) ≐ signedResidueTerm q T D U A n r l := by
  simp only [determinantBody, inst2, subst_signedResidueTerm, subst_pairVectorField, Syn.subst_var, Matrix.cons_val_zero,
    Matrix.cons_val_one]
  ipra_congr (signedResidueTerm (var 0) (var 1) (var 2) (var 3) (var 4) (var 5) (var 6) (var 7) : PTm 8)
    with [field_at q T D U A n l 0, field_at q T D U A n l 1, field_at q T D U A n l 2,
      field_at q T D U A n l 3, field_at q T D U A n l 4, field_at q T D U A n l 5, .eqRefl r,
      field_at q T D U A n l 6]

private theorem terms_reordered_at (q T D U A m l z : PTm k) :
    Γ ⊢[PRAAx] inst2 (reorderedBody determinantBody) z (pairT m (termData q T D U A (succ m) l)) ≐
      signedResidueTerm q T D U A (succ m) (unpackRank m z) l :=
  (reordered_body_at determinantBody m (termData q T D U A (succ m) l) z).eqTrans
    (determinant_body_at q T D U A (succ m) l (unpackRank m z))

/-- The actual retained block of the residue determinant at the
specified last-row column. -/
def residueLastRowBlock (q T D U A m c l : PTm k) : PTm k :=
  rem (ap2 (sumF (offB (reorderedBody determinantBody))) (count m)
    (pairT (count m*c) (pairT m (termData q T D U A (succ m) l)))) q

/-- Each position in the surviving block reads the original signed
term whose word inserts the last row label at the cleared column. -/
theorem residue_last_row_block_term_at (q T D U A m c l r : PTm k) :
    Γ ⊢[PRAAx] inst2 (offB (reorderedBody determinantBody)) r
      (pairT (count m*c) (pairT m (termData q T D U A (succ m) l))) ≐
      signedResidueTerm q T D U A (succ m) (unpackRank m (count m*c+r)) l :=
  (inst2_offB_pair (reorderedBody determinantBody) r (count m*c)
    (pairT m (termData q T D U A (succ m) l))).eqTrans (terms_reordered_at q T D U A m l (count m*c+r))

/-- Read the surviving block through a body with an explicit common
residue scalar, using the actual retained terms in the premise. -/
theorem residue_last_row_block_scale_sum_at (f : PTm 2) (q T D U A m c l a x : PTm k)
    (hq : Γ ⊢[PRAAx] le one q)
    (h : Γ ⊢[PRAAx] .all (lt (var 0) (Syn.shift (count m)) ⟶
      rem (signedResidueTerm (Syn.shift q) (Syn.shift T) (Syn.shift D) (Syn.shift U) (Syn.shift A)
        (succ (Syn.shift m)) (unpackRank (Syn.shift m) (Syn.shift (count m*c) + var 0)) (Syn.shift l)) (Syn.shift q) ≐
      rem (Syn.shift a * inst2 f (var 0) (Syn.shift x)) (Syn.shift q))) :
    Γ ⊢[PRAAx] residueLastRowBlock q T D U A m c l ≐ rem (a * rem (ap2 (sumF f) (count m) x) q) q := by
  let b := offB (reorderedBody determinantBody)
  let y := pairT (count m*c) (pairT m (termData q T D U A (succ m) l))
  have pos := Common.pos_of_one_le hq
  refine (rem_sum_factor b f (count m) q a y x hq ?_).eqTrans
    (rem_mul_congr pos (.eqRefl (rem a q)) (rem_rem' _ pos).eqSymm)
  ipra_enter [hs] using [b, y]
  have h0 := h.allOpen
  simp [Syn.shift] at h0
  exact (congrAp2 remF (residue_last_row_block_term_at _ _ _ _ _ _ _ _ (var 0)) (.eqRefl _)).eqTrans (h0.wk.impE hs)

private theorem other_blocks_zero (q T D U A m c l : PTm k)
    (hc : Γ ⊢[PRAAx] lt c (succ m)) (hl : Γ ⊢[PRAAx] lt l D)
    (cleared : Γ ⊢[PRAAx] clearedBeforeLastRow A m c D) :
    Γ ⊢[PRAAx] outsideMinorBlock (reorderedBody determinantBody) m c (pairT m (termData q T D U A (succ m) l)) := by
  unfold outsideMinorBlock
  ipra_enter [hz, hne] with [hc, hl, cleared] using [column]
  let q' := subst (fun i => var i.succ) q
  let T' := subst (fun i => var i.succ) T
  let D' := subst (fun i => var i.succ) D
  let U' := subst (fun i => var i.succ) U
  let A' := subst (fun i => var i.succ) A
  let m' := subst (fun i => var i.succ) m
  let l' := subst (fun i => var i.succ) l
  have zeroProduct := residue_other_minor_block_zero q' T' D' U' A' m' (subst (fun i => var i.succ) c) _ _
    hc (column_bound _ _ hz) (minor_rank_bound m' (var 0)) (Order.ne_symm hne) cleared
  let Γ' := neg (quo (var 0) (count m') ≐ subst (fun i => var i.succ) c) ::
    lt (var 0) (grid m') :: List.map Fm.shift Γ
  have packed : Γ' ⊢[PRAAx] _ ≐ _ := (divide_spec (count m') (var 0) (words_nonempty _)).andE₁
  have unpack : Γ' ⊢[PRAAx] unpackRank m' (var 0) ≐
      unpackRank m' (count m' * quo (var 0) (count m') + rem (var 0) (count m')) := by
    ipra_congr (unpackRank (var 0) (var 1) : PTm 2) with [.eqRefl _, packed]
  have signed : Γ' ⊢[PRAAx] signedResidueTerm q' T' D' U' A' m'.succ
      (unpackRank m' (count m' * quo (var 0) (count m') + rem (var 0) (count m'))) l' ≐ zero := by
    unfold signedResidueTerm
    exact (congrMul (.eqRefl _) (zero_coordinates_at _ _ _ zeroProduct hl)).eqTrans (by ipra_ring)
  refine (terms_reordered_at _ _ _ _ _ _ _ (var 0)).eqTrans (Prf.eqTrans ?_ signed)
  ipra_congr (signedResidueTerm (var 0) (var 1) (var 2) (var 3) (var 4) (var 5) (var 6) (var 7) : PTm 8)
    with [.eqRefl _, .eqRefl _, .eqRefl _, .eqRefl _, .eqRefl _, .eqRefl _, unpack, .eqRefl _]

private theorem residue_determinant_grouped_sum_at (q T D U A m l : PTm k)
    (hl : Γ ⊢[PRAAx] lt l D) :
    let x := termData q T D U A (succ m) l
    Γ ⊢[PRAAx] entry (residueDeterminant q T D U A (succ m)) l ≐
      rem (ap2 (sumF (reorderedBody determinantBody)) (grid m) (pairT m x)) q := by
  intro x
  have original := residue_determinant_as_signed_sum_at determinantBody q T D U A (succ m) l x hl
    (by ipra_enter [hs] using [x]; exact determinant_body_at _ _ _ _ _ _ _ _)
  exact original.eqTrans (congrAp2 remF (natural_sum_grouped determinantBody m x) (.eqRefl q))

/-- Sum every literal last-row block at the same residue modulus.
The summand may be any primitive-recursive body reading those blocks. -/
theorem residue_determinant_last_row_blocks_at (f : PTm 2) (q T D U A m l y : PTm k)
    (hq : Γ ⊢[PRAAx] le one q) (hl : Γ ⊢[PRAAx] lt l D)
    (h : Γ ⊢[PRAAx] .all (lt (var 0) (succ (Syn.shift m)) ⟶
      rem (inst2 f (var 0) (Syn.shift y)) (Syn.shift q) ≐
        residueLastRowBlock (Syn.shift q) (Syn.shift T) (Syn.shift D) (Syn.shift U)
          (Syn.shift A) (Syn.shift m) (var 0) (Syn.shift l))) :
    Γ ⊢[PRAAx] entry (residueDeterminant q T D U A (succ m)) l ≐
      rem (ap2 (sumF f) (succ m) y) q := by
  let g := reorderedBody determinantBody
  let x := pairT m (termData q T D U A (succ m) l)
  let z := pairT (count m) x
  have blocks : Γ ⊢[PRAAx] ap2 (sumF g) (grid m) x ≐ ap2 (sumF (blkB g)) (succ m) z :=
    (congrAp2 (sumF g) (mul_comm (count m) (succ m)) (.eqRefl x)).eqTrans (block_sum g (succ m) (count m) x)
  refine (residue_determinant_grouped_sum_at q T D U A m l hl).eqTrans
    ((congrAp2 remF blocks (.eqRefl q)).eqTrans
      (rem_sum_congr (blkB g) f z y (succ m) (Common.pos_of_one_le hq) ?_))
  ipra_enter [hc] using [z, x]
  refine (congrAp2 remF ((blk_at g (var 0) (count _) _).eqTrans
    (congrAp2 (sumF (offB g)) (.eqRefl (count _)) (congrPairT (mul_comm (var 0) (count _)) (.eqRefl _)))) (.eqRefl _)).eqTrans ?_
  exact (h.allOpen.wk.impE hc).eqSymm

/-- In a cleared column, the literal residue determinant coordinate
is the one block read by the ordered smaller minor. -/
theorem residue_determinant_one_minor_block_at (q T D U A m c l : PTm k)
    (hc : Γ ⊢[PRAAx] lt c (succ m)) (hl : Γ ⊢[PRAAx] lt l D)
    (cleared : Γ ⊢[PRAAx] clearedBeforeLastRow A m c D) :
    Γ ⊢[PRAAx] entry (residueDeterminant q T D U A (succ m)) l ≐ residueLastRowBlock q T D U A m c l := by
  let x := termData q T D U A (succ m) l
  have restricted := natural_sum_only_minor_block (reorderedBody determinantBody) m c (pairT m x) hc
    (other_blocks_zero q T D U A m c l hc hl cleared)
  exact (residue_determinant_grouped_sum_at q T D U A m l hl).eqTrans
    (congrAp2 remF restricted (.eqRefl q))

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.HeckeColengthResidueMinorBlock
