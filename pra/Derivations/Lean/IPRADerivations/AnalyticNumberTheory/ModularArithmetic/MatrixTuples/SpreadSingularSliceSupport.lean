import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.MatrixTuples.SpreadSingularSliceIdentity

/-! # Multiplication outside an inserted diagonal block

A tuple whose rows and columns vanish on the block is fixed on
either side by any matrix inserted there. -/

set_option autoImplicit false
set_option maxHeartbeats 950000
set_option maxRecDepth 22000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadSingular

open_ipra

variable {n : ℕ} {Γ : List (Fm PTm n)} {p d f k a l i j t B : PTm n}

def avoidsBlock (p d f a k B : PTm n) :=
  let sh := fun x : PTm n => Syn.shift (Syn.shift (Syn.shift x))
  Fm.all (Fm.all (Fm.all (lt (var 2) (sh f) ⟶ lt (var 1) (sh d) ⟶ lt (var 0) (sh d) ⟶
    (within (sh a) (sh k) (var 1) ⋎ within (sh a) (sh k) (var 0)) ⟶
    cell (sh p) (sh d) (sh B) (var 2) (var 1) (var 0) ≐ zero)))

ipra_subst avoidsBlock [Syn.shift_subst,Syn.subst_shift,subst_within,subst_cell]

theorem avoidsBlock_at (h : Γ ⊢[PRAAx] avoidsBlock p d f a k B)
    (hl : Γ ⊢[PRAAx] lt l f) (hi : Γ ⊢[PRAAx] lt i d) (hj : Γ ⊢[PRAAx] lt j d)
    (inb : Γ ⊢[PRAAx] within a k i ⋎ within a k j) :
    Γ ⊢[PRAAx] cell p d B l i j ≐ zero := by
  ipra_elims h at [l,i,j] with [hl,hi,hj,inb] using [avoidsBlock,subst_within,subst_cell]

private theorem terms_left (A : PTm n) (hp : Γ ⊢[PRAAx] le two p)
    (h : Γ ⊢[PRAAx] avoidsBlock p d f a k B)
    (hl : Γ ⊢[PRAAx] lt l f) (hi : Γ ⊢[PRAAx] lt i d) (hj : Γ ⊢[PRAAx] lt j d)
    (ht : Γ ⊢[PRAAx] lt t d) :
    Γ ⊢[PRAAx] cell p d (insertSquare p d f a k A) l i t * cell p d B l t j ≐
      cell p d (identity p d f) l i t * cell p d B l t j := by
  ipra_cases within_cases a k t as [inside,outside] with [hp,h,hl,hi,hj,ht]
  · ipra_rw [avoidsBlock_at h hl ht hj (.orI₁ inside),mul_zero,mul_zero]
  exact congrMul ((insert_outside A hp hl hi ht (.orI₂ outside)).eqTrans
    (identity_cell _ _ _ _ _ _ hp hl hi ht).eqSymm) (.eqRefl _)

private theorem terms_right (A : PTm n) (hp : Γ ⊢[PRAAx] le two p)
    (h : Γ ⊢[PRAAx] avoidsBlock p d f a k B)
    (hl : Γ ⊢[PRAAx] lt l f) (hi : Γ ⊢[PRAAx] lt i d) (hj : Γ ⊢[PRAAx] lt j d)
    (ht : Γ ⊢[PRAAx] lt t d) :
    Γ ⊢[PRAAx] cell p d B l i t * cell p d (insertSquare p d f a k A) l t j ≐
      cell p d B l i t * cell p d (identity p d f) l t j := by
  ipra_cases within_cases a k t as [inside,outside] with [hp,h,hl,hi,hj,ht]
  · ipra_rw [avoidsBlock_at h hl hi ht (.orI₂ inside),zero_mul,zero_mul]
  exact congrMul (.eqRefl _) ((insert_outside A hp hl ht hj (.orI₁ outside)).eqTrans
    (identity_cell _ _ _ _ _ _ hp hl ht hj).eqSymm)

theorem insert_left_fixed (A : PTm n) (hp : Γ ⊢[PRAAx] le two p) (hd : Γ ⊢[PRAAx] le one d)
    (hb : Γ ⊢[PRAAx] lt B (volume p d f)) (h : Γ ⊢[PRAAx] avoidsBlock p d f a k B) :
    Γ ⊢[PRAAx] product p d f (insertSquare p d f a k A) B ≐ B := by
  refine Prf.eqTrans ?_ (left_identity _ _ _ _ hp hd hb)
  refine cells_ext hp hd (product_lt _ _ _ _ _ hp hd) (product_lt _ _ _ _ _ hp hd) ?_
  unfold cellsAgree
  ipra_enter [hl,hi,hj] with [hp,h] using [subst_cell,subst_insertSquare,subst_product,
    subst_identity,subst_avoidsBlock]
  refine (product_cell _ _ _ _ _ _ _ _ hp hl hi hj).eqTrans ((congrAp2 remF ?_ (.eqRefl _)).eqTrans
    (product_cell _ _ _ _ _ _ _ _ hp hl hi hj).eqSymm)
  unfold rowValue
  apply sum_congr_bounded
  ipra_enter [ht] with [hp,h,hl,hi,hj] using [subst_rowData,subst_column,subst_insertSquare,
    subst_identity,subst_avoidsBlock]
  exact (dotTerm _ _ _ _ _ hp ht).eqTrans ((terms_left _ hp h hl hi hj ht).eqTrans
    (dotTerm _ _ _ _ _ hp ht).eqSymm)

theorem insert_right_fixed (A : PTm n) (hp : Γ ⊢[PRAAx] le two p) (hd : Γ ⊢[PRAAx] le one d)
    (hb : Γ ⊢[PRAAx] lt B (volume p d f)) (h : Γ ⊢[PRAAx] avoidsBlock p d f a k B) :
    Γ ⊢[PRAAx] product p d f B (insertSquare p d f a k A) ≐ B := by
  refine Prf.eqTrans ?_ (right_identity _ _ _ _ hp hd hb)
  refine cells_ext hp hd (product_lt _ _ _ _ _ hp hd) (product_lt _ _ _ _ _ hp hd) ?_
  unfold cellsAgree
  ipra_enter [hl,hi,hj] with [hp,h] using [subst_cell,subst_insertSquare,subst_product,
    subst_identity,subst_avoidsBlock]
  refine (product_cell _ _ _ _ _ _ _ _ hp hl hi hj).eqTrans ((congrAp2 remF ?_ (.eqRefl _)).eqTrans
    (product_cell _ _ _ _ _ _ _ _ hp hl hi hj).eqSymm)
  unfold rowValue
  apply sum_congr_bounded
  ipra_enter [ht] with [hp,h,hl,hi,hj] using [subst_rowData,subst_column,subst_insertSquare,
    subst_identity,subst_avoidsBlock]
  exact (dotTerm _ _ _ _ _ hp ht).eqTrans ((terms_right _ hp h hl hi hj ht).eqTrans
    (dotTerm _ _ _ _ _ hp ht).eqSymm)

#print axioms insert_left_fixed
#print axioms insert_right_fixed

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadSingular
