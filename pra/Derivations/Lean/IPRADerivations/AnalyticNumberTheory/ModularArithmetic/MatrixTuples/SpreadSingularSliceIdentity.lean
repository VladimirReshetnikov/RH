import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.MatrixTuples.SpreadSingularSliceProduct

/-! # The block diagonal section preserves identity and products -/

set_option autoImplicit false
set_option maxHeartbeats 1250000
set_option maxRecDepth 24000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadSingular

open_ipra

variable {n : ℕ} {Γ : List (Fm PTm n)} {p d f k a i j l A B t : PTm n}

theorem eqb_offset (a i j : PTm n) : Γ ⊢[PRAAx] eqb (a+i) (a+j) ≐ eqb i j := by
  ipra_cases eq_or_ne i j as [e,h]
  · exact (eqb_of_eq (congrAdd (.eqRefl _) e)).eqTrans (eqb_of_eq e).eqSymm
  exact (eqb_of_ne (.impI (h.wk.impE (add_left_cancel .hyp0)))).eqTrans (eqb_of_ne h).eqSymm

theorem slice_identity (a f : PTm n) (hp : Γ ⊢[PRAAx] le two p)
    (hk : Γ ⊢[PRAAx] le one k) (fit : Γ ⊢[PRAAx] le (a+k) d) :
    Γ ⊢[PRAAx] slice p d f a k (identity p d f) ≐ identity p k f := by
  refine cells_ext hp hk (slice_lt _ _ _ _ hp hk) (identity_lt _ _ _ hp hk) ?_
  unfold cellsAgree
  ipra_enter [hl,hi,hj] with [hp,fit] using [subst_cell,subst_slice,subst_identity]
  exact (slice_cell _ _ _ hp hl hi hj).eqTrans ((identity_cell _ _ _ _ _ _ hp hl
    (offset_lt fit hi) (offset_lt fit hj)).eqTrans ((eqb_offset _ _ _).eqTrans
    (identity_cell _ _ _ _ _ _ hp hl hi hj).eqSymm))

theorem slice_inside (d A : PTm n) (hp : Γ ⊢[PRAAx] le two p)
    (hl : Γ ⊢[PRAAx] lt l f) (u : Γ ⊢[PRAAx] within a k i) (v : Γ ⊢[PRAAx] within a k j) :
    Γ ⊢[PRAAx] cell p k (slice p d f a k A) l (monus i a) (monus j a) ≐ cell p d A l i j := by
  refine (slice_cell d a A hp hl (unoffset_lt u) (unoffset_lt v)).eqTrans ?_
  ipra_rw [← eq_add_of_le u.andE₁,← eq_add_of_le v.andE₁] using [subst_cell]

theorem eqb_unoffset (u : Γ ⊢[PRAAx] within a k i) (v : Γ ⊢[PRAAx] within a k j) :
    Γ ⊢[PRAAx] eqb (monus i a) (monus j a) ≐ eqb i j := by
  refine (eqb_offset a _ _).eqSymm.eqTrans ?_
  ipra_rw [← eq_add_of_le u.andE₁,← eq_add_of_le v.andE₁] using [subst_eqb]

theorem insert_identity (f a k : PTm n) (hp : Γ ⊢[PRAAx] le two p)
    (hd : Γ ⊢[PRAAx] le one d) :
    Γ ⊢[PRAAx] insertSquare p d f a k (identity p k f) ≐ identity p d f := by
  refine cells_ext hp hd (insert_lt _ _ _ _ hp hd) (identity_lt _ _ _ hp hd) ?_
  unfold cellsAgree
  ipra_enter [hl,hi,hj] with [hp] using [subst_cell,subst_insertSquare,subst_identity]
  refine Prf.eqTrans ?_ (identity_cell _ _ _ _ _ _ hp hl hi hj).eqSymm
  let x := Syn.shift (Syn.shift (Syn.shift a))
  let w := Syn.shift (Syn.shift (Syn.shift k))
  ipra_cases within_cases x w (var 1) as [u,o] with [hp,hl,hi,hj]
  · ipra_cases within_cases x w (var 0) as [v,e] with [hp,hl,hi,hj,u]
    · exact (insert_inside _ hp hl hi hj u v).eqTrans ((identity_cell _ _ _ _ _ _ hp hl
        (unoffset_lt u) (unoffset_lt v)).eqTrans (eqb_unoffset u v))
    exact insert_outside _ hp hl hi hj (.orI₂ e)
  exact insert_outside _ hp hl hi hj (.orI₁ o)

private theorem exterior_terms (A B : PTm n)
    (hp : Γ ⊢[PRAAx] le two p) (hl : Γ ⊢[PRAAx] lt l f)
    (hi : Γ ⊢[PRAAx] lt i d) (hj : Γ ⊢[PRAAx] lt j d) (ht : Γ ⊢[PRAAx] lt t d)
    (out : Γ ⊢[PRAAx] (lt i a ⋎ le (a+k) i) ⋎ (lt j a ⋎ le (a+k) j)) :
    Γ ⊢[PRAAx] cell p d (insertSquare p d f a k A) l i t*cell p d (insertSquare p d f a k B) l t j ≐
      eqb i t*eqb t j := by
  ipra_cases out as [u,v] with [hp,hl,hi,hj,ht]
  · have left := insert_outside A hp hl hi ht (.orI₁ u)
    ipra_cases eq_or_ne i t as [e,ne] with [left,hp,hl,ht,hj,u]
    · ipra_rw [e] at u
      exact congrMul left (insert_outside _ hp hl ht hj (.orI₁ u))
    ipra_rw [left,eqb_of_ne ne,zero_mul,zero_mul]
  have right := insert_outside B hp hl ht hj (.orI₂ v)
  ipra_cases eq_or_ne t j as [e,ne] with [right,hp,hl,hi,ht,v]
  · ipra_rw [← e] at v
    exact congrMul (insert_outside _ hp hl hi ht (.orI₂ v)) right
  ipra_rw [right,eqb_of_ne ne,mul_zero,mul_zero]

theorem insert_product_outside (A B : PTm n)
    (hp : Γ ⊢[PRAAx] le two p) (hl : Γ ⊢[PRAAx] lt l f)
    (hi : Γ ⊢[PRAAx] lt i d) (hj : Γ ⊢[PRAAx] lt j d)
    (out : Γ ⊢[PRAAx] (lt i a ⋎ le (a+k) i) ⋎ (lt j a ⋎ le (a+k) j)) :
    Γ ⊢[PRAAx] cell p d (product p d f (insertSquare p d f a k A) (insertSquare p d f a k B)) l i j
      ≐ eqb i j := by
  let I := identity p d f
  have hd := le_trans (Common.one_le_succ _) hi
  have e := left_identity p d f I hp hd (identity_lt _ _ _ hp hd)
  have read : Γ ⊢[PRAAx] cell p d (product p d f I I) l i j ≐ eqb i j := by
    ipra_rw [e] using [subst_cell]
    exact identity_cell _ _ _ _ _ _ hp hl hi hj
  refine (product_cell _ _ _ _ _ _ _ _ hp hl hi hj).eqTrans ((congrAp2 remF ?_ (.eqRefl _)).eqTrans
    ((product_cell _ _ _ I I _ _ _ hp hl hi hj).eqSymm.eqTrans read))
  unfold rowValue I
  apply sum_congr_bounded
  ipra_enter [ht] with [hp,hl,hi,hj,out] using [subst_rowData,subst_column,subst_insertSquare,subst_identity]
  refine (dotTerm _ _ _ _ _ hp ht).eqTrans (Prf.eqTrans ?_ (dotTerm _ _ _ _ _ hp ht).eqSymm)
  exact (exterior_terms _ _ hp hl hi hj ht out).eqTrans
    (congrMul (identity_cell _ _ _ _ _ _ hp hl hi ht).eqSymm (identity_cell _ _ _ _ _ _ hp hl ht hj).eqSymm)

theorem insert_product (hp : Γ ⊢[PRAAx] le two p) (hk : Γ ⊢[PRAAx] le one k)
    (fit : Γ ⊢[PRAAx] le (a+k) d)
    (ha : Γ ⊢[PRAAx] lt A (volume p k f)) (hb : Γ ⊢[PRAAx] lt B (volume p k f)) :
    Γ ⊢[PRAAx] product p d f (insertSquare p d f a k A) (insertSquare p d f a k B) ≐
      insertSquare p d f a k (product p k f A B) := by
  have hd := le_trans hk (le_trans (le_add_left _ _) fit)
  have inside := (slice_product hp hk fit (insert_upper d f a k A hp) (insert_upper d f a k B hp)).eqTrans
    (product_congr _ _ _ (slice_insert hp hk fit ha) (slice_insert hp hk fit hb))
  refine cells_ext hp hd (product_lt _ _ _ _ _ hp hd) (insert_lt _ _ _ _ hp hd) ?_
  unfold cellsAgree
  ipra_enter [hl,hi,hj] with [hp,inside] using [subst_cell,subst_insertSquare,subst_product,subst_slice]
  let x := Syn.shift (Syn.shift (Syn.shift a))
  let w := Syn.shift (Syn.shift (Syn.shift k))
  ipra_cases within_cases x w (var 1) as [u,o] with [hp,hl,hi,hj,inside]
  · ipra_cases within_cases x w (var 0) as [v,e] with [hp,hl,hi,hj,u,inside]
    · refine (slice_inside _ _ hp hl u v).eqSymm.eqTrans ?_
      ipra_rw [inside] using [subst_cell]
      exact (insert_inside _ hp hl hi hj u v).eqSymm
    exact (insert_product_outside _ _ hp hl hi hj (.orI₂ e)).eqTrans
      (insert_outside _ hp hl hi hj (.orI₂ e)).eqSymm
  exact (insert_product_outside _ _ hp hl hi hj (.orI₁ o)).eqTrans
    (insert_outside _ hp hl hi hj (.orI₁ o)).eqSymm

#print axioms slice_identity
#print axioms insert_identity
#print axioms insert_product

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadSingular
