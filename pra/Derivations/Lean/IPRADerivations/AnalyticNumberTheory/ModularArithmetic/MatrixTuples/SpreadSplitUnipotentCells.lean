import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.MatrixTuples.SpreadSingularCellsExt
import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.MatrixTuples.SpreadSplitUnipotent

/-! # Reading the unipotent subgroup on raw tuple words

A tuple has the unipotent shape exactly when its cells outside the
strict upper blocks match the identity. The same cells also suffice
for membership in the larger Bessel sample. -/

set_option autoImplicit false
set_option maxHeartbeats 820000
set_option maxRecDepth 24000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadSplit.Bessel.Rows

open_ipra
open LeanProofs.IPRA.Combinatorics.WeightedTests.ResiduePivot.Coded
open SpreadSingular (cell subst_cell entry_cell)
open SpreadDualVolume (upper dimension subst_upper subst_dimension)

variable {n : ℕ} {Γ : List (Fm PTm n)} {q r k f g i j l x : PTm n}

def pureWord (q r k f x : PTm n) :=
  let s := Syn.shift (Syn.shift (Syn.shift f))
  let a := Syn.shift (Syn.shift (Syn.shift r))
  let b := Syn.shift (Syn.shift (Syn.shift k))
  let p := Syn.shift (Syn.shift (Syn.shift q))
  let y := Syn.shift (Syn.shift (Syn.shift x))
  Fm.all (Fm.all (Fm.all (
    lt (var 2) s ⟶ lt (var 1) (dimension a b) ⟶ lt (var 0) (dimension a b) ⟶
    blockIndex a b (var 1) (var 0) ≐ upper a b ⟶
    cell p (dimension a b) y (var 2) (var 1) (var 0) ≐ eqb (var 1) (var 0))))

ipra_subst pureWord [Syn.subst_shift,Syn.shift_subst,subst_dimension,subst_blockIndex,
  subst_upper,subst_cell,subst_eqb]

theorem pure_cell (h : Γ ⊢[PRAAx] pureWord q r k f x)
    (hl : Γ ⊢[PRAAx] lt l f) (hi : Γ ⊢[PRAAx] lt i (dimension r k))
    (hj : Γ ⊢[PRAAx] lt j (dimension r k))
    (e : Γ ⊢[PRAAx] blockIndex r k i j ≐ upper r k) :
    Γ ⊢[PRAAx] cell q (dimension r k) x l i j ≐ eqb i j := by
  ipra_elims h at [l,i,j] with [hl,hi,hj,e] using
    [pureWord,subst_dimension,subst_blockIndex,subst_upper,subst_cell,subst_eqb]

theorem word_of_pure (hq : Γ ⊢[PRAAx] le two q) (a : Γ ⊢[PRAAx] pure q r k f g) :
    Γ ⊢[PRAAx] pureWord q r k f (Tuple.code q (dimension r k) f g) := by
  dsimp only [pureWord]
  ipra_enter [] with [hq,a] using [subst_pure,Tuple.subst_code,subst_dimension]
  ipra_enter [] with [hq,a] using [subst_pure,Tuple.subst_code,subst_dimension]
  ipra_enter [hl,hi,hj,e] with [hq,a] using [subst_pure,Tuple.subst_code,subst_dimension]
  refine (entry_cell _ _ _ _ _).eqSymm.eqTrans ?_
  exact (Tuple.Fixed.fixed_entry hq a hl hi hj
    ((pureMask_at _ _ _ _).eqTrans (eqb_of_eq e))).eqTrans (entry_identity hq hi hj)

private theorem fields_match {M : PTm 3} {z : PTm n} (hq : Γ ⊢[PRAAx] le two q)
    (h : Γ ⊢[PRAAx] pureWord q r k f x)
    (hl : Γ ⊢[PRAAx] lt l f) (hi : Γ ⊢[PRAAx] lt i (dimension r k))
    (hj : Γ ⊢[PRAAx] lt j (dimension r k))
    (e : Γ ⊢[PRAAx] blockIndex r k i j ≐ upper r k) :
    let d := dimension r k
    Γ ⊢[PRAAx] Tuple.Fixed.field M q d z x l i j ≐
      Tuple.Fixed.field M q d z (Tuple.origin q d f) l i j := by
  dsimp only [Tuple.Fixed.field]
  refine congrMul (.eqRefl _) ?_
  ipra_rw [Tuple.origin_get _ hq hl] using [Combinatorics.WeightedTests.ResiduePivot.subst_digit]
  exact (entry_cell _ _ _ _ _).eqTrans ((pure_cell h hl hi hj e).eqTrans
    (entry_identity hq hi hj).eqSymm)

private theorem fields_zero {M : PTm 3} {z : PTm n} (q d x y l : PTm n)
    (h : Γ ⊢[PRAAx] inst3 M i j z ≐ zero) :
    Γ ⊢[PRAAx] Tuple.Fixed.field M q d z x l i j ≐ Tuple.Fixed.field M q d z y l i j := by
  unfold Tuple.Fixed.field
  ipra_rw [h,zero_mul,zero_mul]

theorem pure_of_word (hq : Γ ⊢[PRAAx] le two q)
    (a : Γ ⊢[PRAAx] pureWord q r k f (Tuple.code q (dimension r k) f g)) :
    Γ ⊢[PRAAx] pure q r k f g := by
  unfold pure pureKeep params
  apply Tuple.Fixed.filter_of_agrees
  unfold Tuple.Fixed.agrees Tuple.Fixed.slot Tuple.Fixed.row
  ipra_enter [hl,hi,hj] with [hq,a] using [subst_pureWord,subst_dimension,Tuple.Fixed.subst_field,
    Tuple.subst_code,Tuple.subst_origin]
  let R := Syn.shift (Syn.shift (Syn.shift r))
  let K := Syn.shift (Syn.shift (Syn.shift k))
  ipra_cases (eq_or_ne (blockIndex R K (var 1) (var 0)) (upper R K)) as [hit,miss]
    with [hq,a,hl,hi,hj]
  · exact fields_match hq a hl hi hj hit
  exact fields_zero _ _ _ _ _ ((pureMask_at _ _ _ _).eqTrans (eqb_of_ne miss))

theorem keep_of_pure (hq : Γ ⊢[PRAAx] le two q) (a : Γ ⊢[PRAAx] pure q r k f g) :
    Γ ⊢[PRAAx] neg (inst2 keep g (params q r k f) ≐ zero) := by
  have b := word_of_pure hq a
  unfold keep params
  apply Tuple.Fixed.filter_of_agrees
  unfold Tuple.Fixed.agrees Tuple.Fixed.slot Tuple.Fixed.row
  ipra_enter [hl,hi,hj] with [hq,b] using [subst_pureWord,subst_dimension,Tuple.Fixed.subst_field,
    Tuple.subst_code,Tuple.subst_origin]
  let R := Syn.shift (Syn.shift (Syn.shift r))
  let K := Syn.shift (Syn.shift (Syn.shift k))
  ipra_cases (eq_or_ne (blockIndex R K (var 1) (var 0)) (upper R K)) as [hit,miss]
    with [hq,b,hl,hi,hj]
  · exact fields_match hq b hl hi hj hit
  exact fields_zero _ _ _ _ _ ((mask_at _ _ _ _).eqTrans (free_upper miss))

#print axioms word_of_pure
#print axioms pure_of_word
#print axioms keep_of_pure

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadSplit.Bessel.Rows
