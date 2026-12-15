import IPRADerivations.Core.LogicTactics
import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalMatrixProductDeterminant
import IPRADerivations.Analysis.RationalArithmetic.Spans.RankAndAnnihilators.GaussianRationalRightMapComposition
import IPRADerivations.Core.BinderTactics
import IPRADerivations.Core.SpecializeTactic

/-! Entrywise transport between the rational product and composition
of right maps. Matrix codes and rational representatives may differ. -/

set_option autoImplicit false
set_option maxHeartbeats 520000

namespace LeanProofs.IPRA.Analysis.RationalSquareComposition

open_ipra
open LeanProofs.IPRA.AnalyticNumberTheory
open GaussianPolynomialDeterminantTerms (cell subst_cell)
open GaussianRationalMatrixFiniteSums (product_lookup scalarDot scalar_body_at)
open GaussianRationalRightMapComposition (right_map_assoc_at)
open GaussianRationalRightMapRank (rightMap right_map_cell subst_rightMap)
open GaussianRationalSyntheticDivision (qmul_congr)
open RationalGaussianEmbedding (embed)
open RationalMatrixProductDeterminant (product product_cell_embedding subst_product)
open RationalRowSpanGaussianEmbedding (matrix matrix_lookup subst_matrix)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def sameRow (A B m i : PTm n) : Fm PTm n := .all (lt (var 0) (Syn.shift m) ⟶
  cell (Syn.shift A) (Syn.shift i) (var 0) ≐ cell (Syn.shift B) (Syn.shift i) (var 0))
def same (A B m : PTm n) : Fm PTm n := .all (lt (var 0) (Syn.shift m) ⟶
  sameRow (Syn.shift A) (Syn.shift B) (Syn.shift m) (var 0))
def mul (A B m : PTm n) := rightMap A B m m m
def lift (A m : PTm n) := matrix A m m
ipra_subst sameRow [Syn.subst_shift,Syn.shift_subst]
ipra_subst same [Syn.subst_shift,Syn.shift_subst]
ipra_subst mul
ipra_subst lift

theorem get {A B m i j : PTm n} (h : Γ ⊢[PRAAx] same A B m)
    (hi : Γ ⊢[PRAAx] lt i m) (hj : Γ ⊢[PRAAx] lt j m) :
    Γ ⊢[PRAAx] cell A i j ≐ cell B i j := by
  ipra_specialize h at i as row with [hi] using [same,subst_sameRow]
  ipra_elim row at j with [hj] using [sameRow]

theorem refl (A m : PTm n) : Γ ⊢[PRAAx] same A A m := by
  unfold same sameRow
  ipra_enter [_hi,_hj]
  exact .eqRefl _

theorem symm {A B m : PTm n} (h : Γ ⊢[PRAAx] same A B m) :
    Γ ⊢[PRAAx] same B A m := by
  unfold same sameRow
  ipra_enter [hi,hj] with [h]
  exact (get h hi hj).eqSymm

theorem trans {A B C m : PTm n} (h : Γ ⊢[PRAAx] same A B m) (k : Γ ⊢[PRAAx] same B C m) :
    Γ ⊢[PRAAx] same A C m := by
  unfold same sameRow
  ipra_enter [hi,hj] with [h,k]
  exact (get h hi hj).eqTrans (get k hi hj)

theorem assoc (A B C m : PTm n) :
    Γ ⊢[PRAAx] same (mul (mul A B m) C m) (mul A (mul B C m) m) m := by
  unfold same sameRow
  ipra_enter [hi,hj] using [subst_mul]
  exact right_map_assoc_at _ _ _ _ _ _ _ _ _ hi hj

private theorem dot {A B C D m i j : PTm n}
    (h : Γ ⊢[PRAAx] same A B m) (k : Γ ⊢[PRAAx] same C D m)
    (hi : Γ ⊢[PRAAx] lt i m) (hj : Γ ⊢[PRAAx] lt j m) :
    Γ ⊢[PRAAx] scalarDot A C m i j ≐ scalarDot B D m i j := by
  unfold scalarDot
  apply GaussianRationalFiniteSum.sum_congr_bounded
  ipra_enter [ht] with [h,k,hi,hj]
  exact (scalar_body_at _ _ _ _ _).eqTrans
    ((qmul_congr (get h hi ht) (get k ht hj)).eqTrans (scalar_body_at _ _ _ _ _).eqSymm)

theorem compose {A B C D m : PTm n}
    (h : Γ ⊢[PRAAx] same A B m) (k : Γ ⊢[PRAAx] same C D m) :
    Γ ⊢[PRAAx] same (mul A C m) (mul B D m) m := by
  unfold same sameRow
  ipra_enter [hi,hj] with [h,k]
  exact (right_map_cell _ _ _ _ _ _ _ hi hj).eqTrans
    ((dot h k hi hj).eqTrans (right_map_cell _ _ _ _ _ _ _ hi hj).eqSymm)

theorem lift_product (A B m : PTm n) :
    Γ ⊢[PRAAx] same (lift (product A B m) m) (mul (lift A m) (lift B m) m) m := by
  unfold same sameRow
  ipra_enter [hi,hj] using [subst_product]
  ipra_scope [i,j] sh Δ shifting [A,B,m]
  exact (matrix_lookup _ _ _ _ _ hi hj).eqTrans ((product_cell_embedding A' B' m' i j hi hj).eqTrans
    ((product_lookup _ _ _ _ _ hi hj).eqTrans (right_map_cell _ _ _ _ _ _ _ hi hj).eqSymm))

theorem read {A B m i j : PTm n} (h : Γ ⊢[PRAAx] same (lift A m) (lift B m) m)
    (hi : Γ ⊢[PRAAx] lt i m) (hj : Γ ⊢[PRAAx] lt j m) :
    Γ ⊢[PRAAx] embed (cell A i j) ≐ embed (cell B i j) :=
  (matrix_lookup _ _ _ _ _ hi hj).eqSymm.eqTrans ((get h hi hj).eqTrans (matrix_lookup _ _ _ _ _ hi hj))

#print axioms lift_product
#print axioms assoc
#print axioms compose

end LeanProofs.IPRA.Analysis.RationalSquareComposition
