import IPRADerivations.Algebra.FiniteFields.Words.FieldRectangle
import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.MatrixTuples.PackedBlockTranspose

/-! # Reading extension-field entries back from prime coordinates

A multiplication matrix evaluated at the first basis vector recovers
the element. In particular, reduction to prime coordinates reflects
vanishing of a canonical input word. -/

set_option autoImplicit false
set_option maxHeartbeats 1100000
set_option maxRecDepth 13000

namespace LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic.PackedRectangle

open_ipra exports

variable {n : ℕ} {Γ : List (Fm PTm n)} {p r s A i j : PTm n}

theorem squareBlock_zero (d : PTm n) (hp : Γ ⊢[PRAAx] le one p)
    (hi : Γ ⊢[PRAAx] lt i r) (hj : Γ ⊢[PRAAx] lt j s) :
    Γ ⊢[PRAAx] squareBlock p d r s zero i j ≐ zero := by
  refine ext hp (squareBlock_lt _ _ _ _ _ _ hp) (zero_lt _ _ hp) ?_
  unfold agree sameColumn
  ipra_enter [hv,hu] with [hp,hi,hj] using [subst_squareBlock,subst_entry]
  exact (squareBlock_entry _ hp hi hj hu hv).eqTrans
    ((GRH.coef_zero_word hp _).eqTrans (GRH.coef_zero_word hp _).eqSymm)

theorem zero_of_transpose (hp : Γ ⊢[PRAAx] le one p) (ha : Γ ⊢[PRAAx] lt A (size p r s))
    (e : Γ ⊢[PRAAx] transpose p r s A ≐ zero) : Γ ⊢[PRAAx] A ≐ zero :=
  (transpose_transpose hp ha).eqSymm.eqTrans
    ((transpose_eq _ _ _ e).eqTrans (transpose_zero _ _ hp))

#print axioms squareBlock_zero
#print axioms zero_of_transpose

end LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic.PackedRectangle

namespace LeanProofs.IPRA.Algebra.FiniteFields

open_ipra exports
open LeanProofs.IPRA.AnalyticNumberTheory.GRH (coef_zero_word)
open LeanProofs.IPRA.AnalyticNumberTheory.GRH.WordField (valid subst_valid pos)
open LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic.PackedRectangle

variable {n : ℕ} {Γ : List (Fm PTm n)} {p f H r s A i j : PTm n}

theorem fieldRectangle_read (A : PTm n) (h : Γ ⊢[PRAAx] valid p f H)
    (hi : Γ ⊢[PRAAx] lt i r) (hj : Γ ⊢[PRAAx] lt j s) :
    Γ ⊢[PRAAx] row p f f (transpose p f f (squareBlock p f r s (fieldRectangle p f H r s A) i j))
      zero ≐ entry (pw p f) r A i j :=
  (row_eq _ _ _ _ ((transpose_eq _ _ _ (fieldRectangle_block A h hi hj)).eqTrans
    (transpose_transpose (pos h) (matrix_lt _ h)))).eqTrans
      (matrix_first h (entry_lt _ _ _ _ (pw_one_le (pos h) _)))

private theorem entry_zero_of_fieldRectangle (h : Γ ⊢[PRAAx] valid p f H)
    (e : Γ ⊢[PRAAx] fieldRectangle p f H r s A ≐ zero) (hi : Γ ⊢[PRAAx] lt i r)
    (hj : Γ ⊢[PRAAx] lt j s) : Γ ⊢[PRAAx] entry (pw p f) r A i j ≐ zero := by
  have read := fieldRectangle_read A h hi hj
  ipra_rw [e,squareBlock_zero f (pos h) hi hj,transpose_zero f f (pos h)]
    at read using [subst_squareBlock,subst_transpose,subst_row]
  exact read.eqSymm.eqTrans (row_zero _ (pos h) h.andE₂.andE₁)

theorem zero_of_fieldRectangle (h : Γ ⊢[PRAAx] valid p f H)
    (ha : Γ ⊢[PRAAx] lt A (size (pw p f) r s))
    (e : Γ ⊢[PRAAx] fieldRectangle p f H r s A ≐ zero) : Γ ⊢[PRAAx] A ≐ zero := by
  have q := pw_one_le (pos h) f
  refine ext q ha (zero_lt _ _ q) ?_
  unfold agree sameColumn
  ipra_enter [hj,hi] with [h,e,q] using [subst_valid,subst_fieldRectangle,subst_entry]
  exact (entry_zero_of_fieldRectangle h e hi hj).eqTrans (coef_zero_word q _).eqSymm

#print axioms fieldRectangle_read
#print axioms zero_of_fieldRectangle

end LeanProofs.IPRA.Algebra.FiniteFields
