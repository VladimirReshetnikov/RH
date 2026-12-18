import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.MatrixTuples.SpreadSingularSliceIdentity

/-! # Units of block triangular tuples and their diagonal blocks

Two inverse tuples with the same triangular pattern give inverse
intervals. Conversely an invertible tuple may be extended by the
identity on any larger interval. -/

set_option autoImplicit false
set_option maxHeartbeats 1150000
set_option maxRecDepth 24000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadSingular

open_ipra
open LeanProofs.IPRA.Combinatorics.WeightedTests.ResiduePivot
open Coded.Tuple (get_lt get_congr limit_flat valid)

variable {n : ℕ} {Γ : List (Fm PTm n)} {p d f k a A B : PTm n}

theorem valid_of_products (hp : Γ ⊢[PRAAx] le two p)
    (ha : Γ ⊢[PRAAx] lt A (volume p d f))
    (right : Γ ⊢[PRAAx] product p d f A B ≐ identity p d f)
    (left : Γ ⊢[PRAAx] product p d f B A ≐ identity p d f) :
    Γ ⊢[PRAAx] valid p d f A := by
  refine .andI (lt_congr (.eqRefl _) (limit_flat _ _ _).eqSymm ha) ?_
  ipra_enter [hl] with [hp,right,left] using [subst_product,subst_identity,Coded.Tuple.subst_get,
    Coded.subst_isUnit]
  have pos := le_trans Common.one_le_two hp
  refine Coded.unit_of_inverse (get_lt _ _ _ pos) (.andI (get_lt _ (Syn.shift B) (var 0) pos) (.andI ?_ ?_))
  · exact (get_product _ _ _ hp hl).eqSymm.eqTrans
      ((get_congr _ _ _ right).eqTrans (get_identity _ hp hl))
  exact (get_product _ _ _ hp hl).eqSymm.eqTrans
    ((get_congr _ _ _ left).eqTrans (get_identity _ hp hl))

theorem slice_valid (hp : Γ ⊢[PRAAx] le two p) (hk : Γ ⊢[PRAAx] le one k)
    (fit : Γ ⊢[PRAAx] le (a+k) d)
    (ha : Γ ⊢[PRAAx] valid p d f A)
    (upper : Γ ⊢[PRAAx] upperAt p d f a k A)
    (back : Γ ⊢[PRAAx] upperAt p d f a k (reciprocal p d f A)) :
    Γ ⊢[PRAAx] valid p k f (slice p d f a k A) := by
  have h := belongs_of_valid hp ha
  have hd := le_trans hk (le_trans (le_add_left _ _) fit)
  refine valid_of_products (B := slice p d f a k (reciprocal p d f A)) hp (slice_lt _ _ _ _ hp hk)
    ((slice_product hp hk fit upper back).eqSymm.eqTrans ?_)
    ((slice_product hp hk fit back upper).eqSymm.eqTrans ?_)
  · ipra_rw [right_inverse _ _ _ _ hp hd h.andE₂] using [subst_slice]
    exact slice_identity _ _ hp hk fit
  ipra_rw [left_inverse _ _ _ _ hp hd h.andE₁ h.andE₂] using [subst_slice]
  exact slice_identity _ _ hp hk fit

theorem insert_valid (hp : Γ ⊢[PRAAx] le two p) (hk : Γ ⊢[PRAAx] le one k)
    (fit : Γ ⊢[PRAAx] le (a+k) d) (ha : Γ ⊢[PRAAx] valid p k f A) :
    Γ ⊢[PRAAx] valid p d f (insertSquare p d f a k A) := by
  have h := belongs_of_valid hp ha
  have hd := le_trans hk (le_trans (le_add_left _ _) fit)
  have u := reciprocal_lt p k f A hp hk
  refine valid_of_products (B := insertSquare p d f a k (reciprocal p k f A)) hp (insert_lt _ _ _ _ hp hd)
    ((insert_product hp hk fit h.andE₁ u).eqTrans ?_)
    ((insert_product hp hk fit u h.andE₁).eqTrans ?_)
  · ipra_rw [right_inverse _ _ _ _ hp hk h.andE₂] using [subst_insertSquare]
    exact insert_identity _ _ _ hp hd
  ipra_rw [left_inverse _ _ _ _ hp hk h.andE₁ h.andE₂] using [subst_insertSquare]
  exact insert_identity _ _ _ hp hd

#print axioms valid_of_products
#print axioms slice_valid
#print axioms insert_valid

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadSingular
