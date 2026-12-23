import IPRADerivations.Algebra.FiniteFields.Words.FieldHankel
import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.MatrixTuples.PackedSquareBlockActions
import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.MatrixTuples.PackedFrameProjection

/-! # The field transpose in prime coordinates

If Y expands a field rectangle A and Z expands Aᵀ, the block pairing
K gives Yᵀ K = K Z with one copy of K per field coordinate. Thus a
matrix is killed by Z exactly when the corresponding dual coordinates
are killed by Yᵀ. -/

set_option autoImplicit false
set_option maxHeartbeats 950000
set_option maxRecDepth 5200

namespace LeanProofs.IPRA.Algebra.FiniteFields

open_ipra exports
open LeanProofs.IPRA.AnalyticNumberTheory.GRH.WordField (valid subst_valid pos base)
open LeanProofs.IPRA.AnalyticNumberTheory.GRH.WordField.Annihilator (point_lt)
open LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic
open PackedRectangle

variable {n : ℕ} {Γ : List (Fm PTm n)} {p f H r s i j : PTm n}

theorem fieldHankel_intertwines (r : PTm n) (h : Γ ⊢[PRAAx] valid p f H) :
    let K := copies p f r (fieldHankel p f H)
    Γ ⊢[PRAAx] mul p (f*r) (f*r) (f*r) (companionBlocks p f H r) K ≐
      mul p (f*r) (f*r) (f*r) K (dualBlocks p f H r) := by
  have hf := h.andE₂.andE₁
  have e : Γ ⊢[PRAAx] mul p f f f (companionMatrix p f H) (fieldHankel p f H) ≐
      mul p f f f (fieldHankel p f H) (transpose p f f (companionMatrix p f H)) :=
    (fieldHankel_scalar h (point_lt h)).eqSymm
  dsimp only
  unfold dualBlocks companionBlocks
  ipra_rw [transpose_copies _ _ (pos h) hf,copies_mul _ _ _ (base h) hf,
    copies_mul _ _ _ (base h) hf,e] using [subst_mul,subst_copies]

theorem fieldRectangle_dual_block (A : PTm n) (h : Γ ⊢[PRAAx] valid p f H)
    (hi : Γ ⊢[PRAAx] lt i r) (hj : Γ ⊢[PRAAx] lt j s) :
    Γ ⊢[PRAAx] squareBlock p f s r (transpose p (f*r) (f*s) (fieldRectangle p f H r s A)) j i ≐
      multiplicationMatrix p f H (entry (pw p f) r A i j) :=
  (squareBlock_transpose f _ (pos h) hi hj).eqTrans
    ((transpose_eq _ _ _ (fieldRectangle_block A h hi hj)).eqTrans
      (transpose_transpose (pos h) (matrix_lt _ h)))

private theorem fieldRectangle_transpose_block (A : PTm n) (h : Γ ⊢[PRAAx] valid p f H)
    (hi : Γ ⊢[PRAAx] lt i r) (hj : Γ ⊢[PRAAx] lt j s) :
    let K := fieldHankel p f H
    let Y := fieldRectangle p f H r s A
    let Z := fieldRectangle p f H s r (transpose (pw p f) r s A)
    Γ ⊢[PRAAx] squareBlock p f s r
      (mul p (f*s) (f*r) (f*r) (transpose p (f*r) (f*s) Y) (copies p f r K)) j i ≐
      squareBlock p f s r (mul p (f*s) (f*s) (f*r) (copies p f s K) Z) j i := by
  have hp := pos h
  have hf := h.andE₂.andE₁
  have hk := fieldHankel_lt h
  have hq := pw_one_le hp f
  have b := fieldRectangle_block (transpose (pw p f) r s A) h hj hi
  ipra_rw [transpose_at A hq hj hi] at b using [subst_transpose,subst_multiplicationMatrix]
  exact (squareBlock_mul_copies _ hp hf hk hj hi).eqTrans
    ((mul_eq _ _ _ _ (fieldRectangle_dual_block A h hi hj) (.eqRefl _)).eqTrans
      ((fieldHankel_scalar h (entry_lt _ _ _ _ hq)).eqSymm.eqTrans
        ((mul_eq _ _ _ _ (.eqRefl _) b.eqSymm).eqTrans
          (squareBlock_copies_mul _ hp hf hk hj hi).eqSymm)))

theorem fieldRectangle_transpose (r s A : PTm n) (h : Γ ⊢[PRAAx] valid p f H) :
    let K := fieldHankel p f H
    let Y := fieldRectangle p f H r s A
    let Z := fieldRectangle p f H s r (transpose (pw p f) r s A)
    Γ ⊢[PRAAx] mul p (f*s) (f*r) (f*r) (transpose p (f*r) (f*s) Y) (copies p f r K) ≐
      mul p (f*s) (f*s) (f*r) (copies p f s K) Z := by
  have hp := pos h
  dsimp only
  refine ext_squareBlocks hp h.andE₂.andE₁ (mul_lt _ _ _ _ _ hp) (mul_lt _ _ _ _ _ hp) ?_
  unfold agreeSquareBlocks agreeSquareRow
  ipra_enter [hj,hi] with [h] using [subst_valid,subst_squareBlock,subst_transpose,
    subst_fieldRectangle,subst_fieldHankel,subst_copies,subst_mul]
  exact fieldRectangle_transpose_block _ h hi hj

theorem fieldRectangle_transpose_kernel (r s A w X : PTm n) (h : Γ ⊢[PRAAx] valid p f H) :
    let K := fieldHankel p f H
    let Y := fieldRectangle p f H r s A
    let Z := fieldRectangle p f H s r (transpose (pw p f) r s A)
    Γ ⊢[PRAAx] Fm.iff
      (mul p (f*s) (f*r) w (transpose p (f*r) (f*s) Y) (mul p (f*r) (f*r) w (copies p f r K) X) ≐ zero)
      (mul p (f*s) (f*r) w Z X ≐ zero) := by
  have hp := pos h
  have e := (PackedRectangle.mul_assoc _ _ _ w _ _ X hp).eqSymm.eqTrans
    ((mul_eq p (f*s) (f*r) w (fieldRectangle_transpose r s A h) (.eqRefl X)).eqTrans
      (PackedRectangle.mul_assoc _ _ _ _ _ _ _ hp))
  have b := (fieldHankel_copies s h).andE₂.andE₂
  have two_le := base h
  refine .andI ?_ ?_
  · ipra_enter [kill] with [hp,two_le,b,e]
    exact frame_cancel two_le b (mul_lt _ _ _ _ _ hp) (PackedRectangle.zero_lt _ _ hp)
      ((e.eqSymm.eqTrans kill).eqTrans (PackedRectangle.mul_zero _ _ _ _ hp).eqSymm)
  ipra_enter [kill] with [hp,e]
  exact e.eqTrans ((mul_eq _ _ _ _ (.eqRefl _) kill).eqTrans (PackedRectangle.mul_zero _ _ _ _ hp))

#print axioms fieldHankel_intertwines
#print axioms fieldRectangle_dual_block
#print axioms fieldRectangle_transpose
#print axioms fieldRectangle_transpose_kernel

end LeanProofs.IPRA.Algebra.FiniteFields
