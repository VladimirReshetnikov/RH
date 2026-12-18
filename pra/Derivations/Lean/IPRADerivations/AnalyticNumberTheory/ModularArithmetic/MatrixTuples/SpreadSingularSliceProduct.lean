import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.MatrixTuples.SpreadSingularSlice
import IPRADerivations.Foundations.BlockedSum

/-! # Reading one diagonal block of a triangular product

In the rows of the chosen block the left factor must vanish before
the block. In its columns the right factor must vanish after it.
These are the only restrictions used in the dot product. -/

set_option autoImplicit false
set_option maxHeartbeats 1250000
set_option maxRecDepth 25000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadSingular

open_ipra
open LeanProofs.IPRA.Foundations.BlockedSum (sum_trim)

variable {n : ℕ} {Γ : List (Fm PTm n)} {p d f k a i j l A B t : PTm n}

def excluded (a k i j : PTm n) :=
  (within a k i ⋏ lt j a) ⋎ (within a k j ⋏ le (a+k) i)

def upperAt (p d f a k A : PTm n) :=
  let u := Syn.shift (Syn.shift (Syn.shift a))
  let v := Syn.shift (Syn.shift (Syn.shift k))
  let D := Syn.shift (Syn.shift (Syn.shift d))
  Fm.all (Fm.all (Fm.all (lt (var 2) (Syn.shift (Syn.shift (Syn.shift f))) ⟶
    lt (var 1) D ⟶ lt (var 0) D ⟶ excluded u v (var 1) (var 0) ⟶
    cell (Syn.shift (Syn.shift (Syn.shift p))) D (Syn.shift (Syn.shift (Syn.shift A)))
      (var 2) (var 1) (var 0) ≐ zero)))

ipra_subst excluded [subst_within]
ipra_subst upperAt [Syn.subst_shift,Syn.shift_subst,subst_excluded,subst_cell]

theorem upperAt_cell (h : Γ ⊢[PRAAx] upperAt p d f a k A)
    (hl : Γ ⊢[PRAAx] lt l f) (hi : Γ ⊢[PRAAx] lt i d) (hj : Γ ⊢[PRAAx] lt j d)
    (e : Γ ⊢[PRAAx] excluded a k i j) : Γ ⊢[PRAAx] cell p d A l i j ≐ zero := by
  ipra_elims h at [l,i,j] with [hl,hi,hj,e] using [upperAt,subst_excluded,subst_cell]

theorem excluded_lt (e : Γ ⊢[PRAAx] excluded a k i j) : Γ ⊢[PRAAx] lt j i := by
  ipra_cases e as [b,c]
  · exact lt_of_lt_of_le b.andE₂ b.andE₁.andE₁
  exact lt_of_lt_of_le c.andE₁.andE₂ c.andE₂

theorem insert_upper (d f a k A : PTm n) (hp : Γ ⊢[PRAAx] le two p) :
    Γ ⊢[PRAAx] upperAt p d f a k (insertSquare p d f a k A) := by
  dsimp only [upperAt]
  ipra_enter [hl,hi,hj,e] with [hp] using [subst_excluded,subst_cell,subst_insertSquare]
  refine (insert_outside _ hp hl hi hj ?_).eqTrans (eqb_of_ne (Order.ne_symm (Common.ne_of_lt (excluded_lt e))))
  ipra_cases e as [b,c]
  · exact .orI₂ (.orI₁ b.andE₂)
  exact .orI₁ (.orI₂ c.andE₂)

def dotArgs (p d A B l i j : PTm n) := pairT i (rowData p d A l (column p d B l j))

ipra_subst dotArgs [subst_rowData,subst_column]

theorem dotTerm (A B l i j : PTm n) (hp : Γ ⊢[PRAAx] le two p)
    (ht : Γ ⊢[PRAAx] lt t d) :
    Γ ⊢[PRAAx] inst2 factorBody t (dotArgs p d A B l i j) ≐ cell p d A l i t*cell p d B l t j :=
  (factor_at _ _ _ _ _ _ _).eqTrans (congrMul (.eqRefl _) (column_digit _ _ _ _ _ _ hp ht))

theorem dot_slice (hp : Γ ⊢[PRAAx] le two p) (fit : Γ ⊢[PRAAx] le (a+k) d)
    (ha : Γ ⊢[PRAAx] upperAt p d f a k A) (hb : Γ ⊢[PRAAx] upperAt p d f a k B)
    (hl : Γ ⊢[PRAAx] lt l f) (hi : Γ ⊢[PRAAx] lt i k) (hj : Γ ⊢[PRAAx] lt j k) :
    Γ ⊢[PRAAx] ap2 (sumF factorBody) d (dotArgs p d A B l (a+i) (a+j)) ≐
      ap2 (sumF factorBody) k (dotArgs p k (slice p d f a k A) (slice p d f a k B) l i j) := by
  have u := within_add a hi
  have v := within_add a hj
  have ltI := offset_lt fit hi
  have ltJ := offset_lt fit hj
  refine (sum_trim _ _ _ _ fit ?_).eqTrans ((sum_split _ a k _).eqTrans ?_)
  · ipra_enter [ht,endAt] with [hp,hb,v,hl,ltJ] using [subst_upperAt,subst_within,subst_dotArgs,subst_inst2]
    exact (dotTerm _ _ _ _ _ hp ht).eqTrans ((congrMul (.eqRefl _)
      (upperAt_cell hb hl ht ltJ (.orI₂ (.andI v endAt)))).eqTrans (mul_zero _))
  refine (congrAdd (sum_zero_of_bounded _ _ _ ?_) (sum_congr_bounded _ _ _ _ _ ?_)).eqTrans (zero_add _)
  · ipra_enter [ht] with [hp,ha,u,hl,ltI,fit] using [subst_upperAt,subst_within,subst_dotArgs,subst_inst2]
    have t := lt_of_lt_of_le ht (le_trans (le_add_right _ _) fit)
    exact (dotTerm _ _ _ _ _ hp t).eqTrans ((congrMul
      (upperAt_cell ha hl ltI t (.orI₁ (.andI u ht))) (.eqRefl _)).eqTrans (zero_mul _))
  ipra_enter [ht] with [hp,hl,hi,hj,fit] using [subst_dotArgs,subst_inst2,subst_slice]
  refine (inst2_offB_pair _ _ _ _).eqTrans ((dotTerm _ _ _ _ _ hp (offset_lt fit ht)).eqTrans ?_)
  exact (congrMul (slice_cell _ _ _ hp hl hi ht).eqSymm
    (slice_cell _ _ _ hp hl ht hj).eqSymm).eqTrans (dotTerm _ _ _ _ _ hp ht).eqSymm

theorem slice_product (hp : Γ ⊢[PRAAx] le two p) (hk : Γ ⊢[PRAAx] le one k)
    (fit : Γ ⊢[PRAAx] le (a+k) d)
    (ha : Γ ⊢[PRAAx] upperAt p d f a k A) (hb : Γ ⊢[PRAAx] upperAt p d f a k B) :
    Γ ⊢[PRAAx] slice p d f a k (product p d f A B) ≐
      product p k f (slice p d f a k A) (slice p d f a k B) := by
  refine cells_ext hp hk (slice_lt _ _ _ _ hp hk) (product_lt _ _ _ _ _ hp hk) ?_
  unfold cellsAgree
  ipra_enter [hl,hi,hj] with [hp,fit,ha,hb] using [subst_upperAt,subst_cell,subst_slice,subst_product]
  refine (slice_cell _ _ _ hp hl hi hj).eqTrans ((product_cell _ _ _ _ _ _ _ _ hp hl
    (offset_lt fit hi) (offset_lt fit hj)).eqTrans ?_)
  exact (congrAp2 remF (dot_slice hp fit ha hb hl hi hj) (.eqRefl _)).eqTrans
    (product_cell _ _ _ _ _ _ _ _ hp hl hi hj).eqSymm

#print axioms insert_upper
#print axioms slice_product

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadSingular
