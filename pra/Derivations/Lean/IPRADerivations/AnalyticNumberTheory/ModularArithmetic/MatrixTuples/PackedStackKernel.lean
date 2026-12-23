import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.MatrixTuples.PackedStack
import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.MatrixTuples.ColumnPackedAction
import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.MatrixTuples.PackedDiagonalCopies
import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.MatrixTuples.PackedFrameShearSplit

/-! # Reading a product and its kernel one block at a time -/

set_option autoImplicit false
set_option maxHeartbeats 800000

namespace LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic.PackedRectangle

open_ipra
open GRH (coef coef_zero_word)
open ColumnFrames (vector_entry)

variable {n : ℕ} {Γ : List (Fm PTm n)} {p m d r k z i X M N : PTm n} {f : PTm 2}

theorem rowBlock_zero (d k : PTm n) (hp : Γ ⊢[PRAAx] le one p) (hi : Γ ⊢[PRAAx] lt i r) :
    Γ ⊢[PRAAx] rowBlock p d r k zero i ≐ zero := by
  refine ext hp (rowBlock_lt _ _ _ _ _ hp) (zero_lt _ _ hp) ?_
  unfold agree sameColumn
  ipra_enter [hj,hu] with [hp,hi] using [subst_entry,subst_rowBlock]
  exact (rowBlock_entry _ hp hi hu hj).eqTrans
    ((coef_zero_word hp _).eqTrans (coef_zero_word hp _).eqSymm)

/-- The caller may use any expression M for the block at i. -/
theorem stack_product_at (k X : PTm n) (hp : Γ ⊢[PRAAx] le one p) (hd : Γ ⊢[PRAAx] le one d)
    (hi : Γ ⊢[PRAAx] lt i r) (hm : Γ ⊢[PRAAx] lt M (size p d m))
    (read : Γ ⊢[PRAAx] inst2 f i z ≐ M) :
    Γ ⊢[PRAAx] rowBlock p d r k (mul p (d*r) m k (stack f p d r m z) X) i ≐ mul p d m k M X := by
  have block := (rowBlock_stack hp hd hi (lt_congr read.eqSymm (.eqRefl _) hm)).eqTrans read
  exact (rowBlock_mul_right _ _ _ _ _ hp hi).eqTrans (mul_eq _ _ _ _ block (.eqRefl _))

theorem rowBlock_column_coef (X : PTm n) {j : PTm n} (hp : Γ ⊢[PRAAx] le one p)
    (hi : Γ ⊢[PRAAx] lt i r) (hj : Γ ⊢[PRAAx] lt j d) :
    Γ ⊢[PRAAx] coef p X (i*d+j) ≐ coef p (rowBlock p d r one X i) j :=
  (vector_entry _ _ _ _).eqSymm.eqTrans
    ((rowBlock_entry X hp hi hj (le_refl one)).eqSymm.eqTrans (vector_entry _ _ _ _))

theorem block_kernel (hp : Γ ⊢[PRAAx] le one p) (hd : Γ ⊢[PRAAx] le one d)
    (hi : Γ ⊢[PRAAx] lt i r) (hm : Γ ⊢[PRAAx] lt M (size p d m))
    (read : Γ ⊢[PRAAx] inst2 f i z ≐ M)
    (kill : Γ ⊢[PRAAx] mul p (d*r) m k (stack f p d r m z) X ≐ zero) :
    Γ ⊢[PRAAx] mul p d m k M X ≐ zero :=
  (stack_product_at k X hp hd hi hm read).eqSymm.eqTrans
    ((rowBlock_eq _ _ _ _ _ kill).eqTrans (rowBlock_zero d k hp hi))

theorem zero_of_parts (hp : Γ ⊢[PRAAx] le one p) (hn : Γ ⊢[PRAAx] N ≐ m+d)
    (hx : Γ ⊢[PRAAx] lt X (size p N k)) (a : Γ ⊢[PRAAx] upperPart p m d k X ≐ zero)
    (b : Γ ⊢[PRAAx] lowerPart p m d k X ≐ zero) : Γ ⊢[PRAAx] X ≐ zero := by
  have parts := vertical_parts hp hn hx
  ipra_rw [a,b,vertical_zeros _ hp hn] at parts using [subst_vertical]
  exact parts.eqSymm

#print axioms rowBlock_zero
#print axioms stack_product_at
#print axioms rowBlock_column_coef
#print axioms block_kernel
#print axioms zero_of_parts

end LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic.PackedRectangle
