import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalPermutationCommutation

/-! # Intertwining rectangular matrices under permutations

A row reindexing and a column reindexing may act on different
intervals and use independent parameters. Simultaneous invariance
of the entries intertwines both actions and their inverses. -/

set_option autoImplicit false
set_option maxHeartbeats 1000000
set_option maxRecDepth 16000

namespace LeanProofs.IPRA.Analysis.RationalPermutationMatrix

open_ipra
open GaussianPolynomialDeterminantTerms (cell subst_cell)
open GaussianRationalRowIndependence (transpose subst_transpose transpose_lookup)
open GaussianRationalPermutationSum (range_at inverse_at)
open RationalPermutationSum (permutes subst_permutes)
open RationalArgmin (rationalEq subst_rationalEq)
open RationalDivision (rationalEq_of_eq rationalEq_trans rationalEq_symm)
open RationalMatrixAlgebra (matEq matEqRow matEq_trans matEq_symm cell_congr
  matMul matMul_congr_left matMul_congr_right subst_matMul)

variable {n : ℕ} {Γ : List (Fm PTm n)}
variable {p q r s : PTm 2} {M N W z w i j : PTm n}

def invariantRectRow (p r : PTm 2) (W N z w i : PTm n) :=
  Fm.all (lt (var 0) (Syn.shift N) ⟶
    rationalEq (cell (Syn.shift W) (inst2 p (Syn.shift i) (Syn.shift z)) (inst2 r (var 0) (Syn.shift w)))
      (cell (Syn.shift W) (Syn.shift i) (var 0)))

def invariantRect (p r : PTm 2) (W M N z w : PTm n) :=
  Fm.all (lt (var 0) (Syn.shift M) ⟶
    invariantRectRow p r (Syn.shift W) (Syn.shift N) (Syn.shift z) (Syn.shift w) (var 0))

ipra_subst invariantRectRow [Syn.shift_subst,Syn.subst_shift,subst_rationalEq,subst_cell,subst_inst2]
ipra_subst invariantRect [Syn.shift_subst,Syn.subst_shift,subst_invariantRectRow]

theorem invariantRect_at (h : Γ ⊢[PRAAx] invariantRect p r W M N z w)
    (hi : Γ ⊢[PRAAx] lt i M) (hj : Γ ⊢[PRAAx] lt j N) :
    Γ ⊢[PRAAx] rationalEq (cell W (inst2 p i z) (inst2 r j w)) (cell W i j) := by
  have row : Γ ⊢[PRAAx] invariantRectRow p r W N z w i := by
    ipra_elim h at i with [hi] using [invariantRect,subst_invariantRectRow]
  ipra_elim row at j with [hj] using [invariantRectRow,subst_rationalEq,subst_cell,subst_inst2]

theorem intertwines (left : Γ ⊢[PRAAx] permutes p q M z) (right : Γ ⊢[PRAAx] permutes r s N w)
    (h : Γ ⊢[PRAAx] invariantRect p r W M N z w) :
    Γ ⊢[PRAAx] matEq (matMul (matrix p M z) W M M N) (matMul W (matrix r N w) M N N) M N := by
  unfold matEq matEqRow
  ipra_enter [hi,hj] with [left,right,h] using [subst_permutes,subst_invariantRect,subst_cell,
    subst_rationalEq,subst_matrix,subst_matMul]
  have e := invariantRect_at h hi (range_at s _ _ _ right.andE₂.andE₁ hj)
  have back := inverse_at s r _ _ _ right.andE₂.andE₂.andE₂ hj
  refine rationalEq_trans (mul_at _ left.andE₁ hi hj) ?_
  exact rationalEq_trans (rationalEq_of_eq (cell_congr (.eqRefl _) (.eqRefl _) back.eqSymm))
    (rationalEq_trans e (rationalEq_symm (mul_right_at _ right hi hj)))

theorem inverse_invariantRect (left : Γ ⊢[PRAAx] permutes p q M z) (right : Γ ⊢[PRAAx] permutes r s N w)
    (h : Γ ⊢[PRAAx] invariantRect p r W M N z w) :
    Γ ⊢[PRAAx] invariantRect q s W M N z w := by
  unfold invariantRect invariantRectRow
  ipra_enter [hi,hj] with [left,right,h] using [subst_permutes,subst_invariantRect,subst_cell,
    subst_rationalEq,subst_inst2]
  have e := invariantRect_at h (range_at q _ _ _ left.andE₂.andE₁ hi)
    (range_at s _ _ _ right.andE₂.andE₁ hj)
  exact rationalEq_trans (rationalEq_symm e) (rationalEq_of_eq (cell_congr (.eqRefl _)
    (inverse_at q p _ _ _ left.andE₂.andE₂.andE₂ hi)
    (inverse_at s r _ _ _ right.andE₂.andE₂.andE₂ hj)))

private theorem reverse_perm (h : Γ ⊢[PRAAx] permutes p q M z) :
    Γ ⊢[PRAAx] permutes q p M z :=
  .andI h.andE₂.andE₁ (.andI h.andE₁ (.andI h.andE₂.andE₂.andE₂ h.andE₂.andE₂.andE₁))

theorem inverse_intertwines (left : Γ ⊢[PRAAx] permutes p q M z) (right : Γ ⊢[PRAAx] permutes r s N w)
    (h : Γ ⊢[PRAAx] invariantRect p r W M N z w) :
    Γ ⊢[PRAAx] matEq (matMul (matrix q M z) W M M N) (matMul W (matrix s N w) M N N) M N :=
  intertwines (reverse_perm left) (reverse_perm right) (inverse_invariantRect left right h)

theorem transpose_intertwines (left : Γ ⊢[PRAAx] permutes p q M z) (right : Γ ⊢[PRAAx] permutes r s N w)
    (h : Γ ⊢[PRAAx] invariantRect p r W M N z w) :
    Γ ⊢[PRAAx] matEq (matMul (transpose (matrix p M z) M M) W M M N)
      (matMul W (transpose (matrix r N w) N N) M N N) M N :=
  matEq_trans (matMul_congr_left W M M N (transpose_inverse left))
    (matEq_trans (inverse_intertwines left right h)
      (matEq_symm (matMul_congr_right W M N N (transpose_inverse right))))

theorem transpose_invariantRect (left : Γ ⊢[PRAAx] permutes p q M z) (right : Γ ⊢[PRAAx] permutes r s N w)
    (h : Γ ⊢[PRAAx] invariantRect p r W M N z w) :
    Γ ⊢[PRAAx] invariantRect r p (transpose W M N) N M w z := by
  unfold invariantRect invariantRectRow
  ipra_enter [hj,hi] with [left,right,h] using [subst_permutes,subst_invariantRect,
    subst_transpose,subst_cell,subst_rationalEq,subst_inst2]
  have a := range_at p _ _ _ left.andE₁ hi
  have b := range_at r _ _ _ right.andE₁ hj
  exact rationalEq_trans (rationalEq_of_eq (transpose_lookup _ _ _ _ _ b a))
    (rationalEq_trans (invariantRect_at h hi hj) (rationalEq_of_eq (transpose_lookup _ _ _ _ _ hj hi).eqSymm))

theorem intertwines_transpose (left : Γ ⊢[PRAAx] permutes p q M z) (right : Γ ⊢[PRAAx] permutes r s N w)
    (h : Γ ⊢[PRAAx] invariantRect p r W M N z w) :
    Γ ⊢[PRAAx] matEq (matMul (matrix r N w) (transpose W M N) N N M)
      (matMul (transpose W M N) (matrix p M z) N M M) N M :=
  intertwines right left (transpose_invariantRect left right h)

#print axioms intertwines
#print axioms inverse_intertwines
#print axioms transpose_intertwines
#print axioms intertwines_transpose

end LeanProofs.IPRA.Analysis.RationalPermutationMatrix
