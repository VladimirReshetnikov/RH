import IPRADerivations.Analysis.LinearAlgebra.Gram.SpreadMatrixEquality
import IPRADerivations.Analysis.RationalArithmetic.FiniteSums.QSumTactics
import IPRADerivations.Core.Chain

/-! # Appending one scalar block to a square Gaussian matrix

The description uses only entries in the specified rectangle. Splitting
the last summand of a dot product preserves the block structure even
when the original square matrix has size zero. -/

set_option autoImplicit false
set_option maxHeartbeats 500000

namespace LeanProofs.IPRA.Analysis.GaussianFinalBlock

open_ipra
open LeanProofs.IPRA.AnalyticNumberTheory.GRH
open GaussianPolynomialDeterminantTerms (cell subst_cell)
open GaussianRationalConjugation (point subst_point point_congr point_zero)
open GaussianRationalHorner (qzero subst_qzero qmul subst_qmul qmul_canonical)
open GaussianRationalMatrixFiniteSums (scalarDot subst_scalarData scalar_body_at scalar_dot_succ
  scalar_dot_canonical)
open GaussianRationalRightMapRank (rightMap subst_rightMap right_map_cell)
open GaussianRationalSyntheticDivision (qzero_add qadd_congr qmul_congr qmul_zero_left qmul_zero_right)
open GaussianReciprocalHorner (qadd_zero_right)
open SpreadMatrixTrace (same subst_same row read)
open SpreadOrthogonalProjector (adjoint subst_adjoint adjoint_at gram)

variable {n : ℕ} {Γ : List (Fm PTm n)} {F W s m i j : PTm n}

def finalBlock (F W s m : PTm n) :=
  cell F m m ≐ s ⋏
  Fm.all (lt (var 0) (Syn.shift m) ⟶ cell (Syn.shift F) (Syn.shift m) (var 0) ≐ qzero) ⋏
  Fm.all (lt (var 0) (Syn.shift m) ⟶ cell (Syn.shift F) (var 0) (Syn.shift m) ≐ qzero) ⋏
  same F W m m

ipra_subst finalBlock [subst_cell,subst_qzero,subst_same]

theorem pivot (h : Γ ⊢[PRAAx] finalBlock F W s m) : Γ ⊢[PRAAx] cell F m m ≐ s :=
  h.andE₁

theorem last_row (h : Γ ⊢[PRAAx] finalBlock F W s m) (hj : Γ ⊢[PRAAx] lt j m) :
    Γ ⊢[PRAAx] cell F m j ≐ qzero := by
  have e := h.andE₂.andE₁
  ipra_elim e at j with [hj] using [subst_cell,subst_qzero]

theorem last_column (h : Γ ⊢[PRAAx] finalBlock F W s m) (hi : Γ ⊢[PRAAx] lt i m) :
    Γ ⊢[PRAAx] cell F i m ≐ qzero := by
  have e := h.andE₂.andE₂.andE₁
  ipra_elim e at i with [hi] using [subst_cell,subst_qzero]

theorem interior (h : Γ ⊢[PRAAx] finalBlock F W s m)
    (hi : Γ ⊢[PRAAx] lt i m) (hj : Γ ⊢[PRAAx] lt j m) :
    Γ ⊢[PRAAx] cell F i j ≐ cell W i j :=
  read h.andE₂.andE₂.andE₂ hi hj

theorem block_adjoint (h : Γ ⊢[PRAAx] finalBlock F W s m) :
    Γ ⊢[PRAAx] finalBlock (adjoint F (succ m) (succ m)) (adjoint W m m) (point s) m := by
  have hm := Order.lt_succ_of_le (le_refl (Γ := Γ) m)
  refine .andI ((adjoint_at _ _ _ _ _ hm hm).eqTrans (point_congr (pivot h)))
    (.andI ?_ (.andI ?_ ?_))
  · ipra_enter [hj] with [h,hm] using [subst_cell,subst_adjoint,subst_finalBlock]
    exact ipra_chain [adjoint_at _ _ _ _ _ (Order.lt_succ_of_le (le_of_lt hj)) hm,
      point_congr (last_column h hj),point_zero]
  · ipra_enter [hi] with [h,hm] using [subst_cell,subst_adjoint,subst_finalBlock]
    exact ipra_chain [adjoint_at _ _ _ _ _ hm (Order.lt_succ_of_le (le_of_lt hi)),
      point_congr (last_row h hi),point_zero]
  · unfold same row
    ipra_enter [hi,hj] with [h] using [subst_cell,subst_adjoint,subst_finalBlock]
    exact ipra_chain [adjoint_at _ _ _ _ _ (Order.lt_succ_of_le (le_of_lt hj))
      (Order.lt_succ_of_le (le_of_lt hi)),point_congr (interior h hj hi),← adjoint_at _ _ _ _ _ hj hi]

variable {G V t : PTm n}

private theorem product_row (G : PTm n) (h : Γ ⊢[PRAAx] finalBlock F W s m)
    (hj : Γ ⊢[PRAAx] lt j (succ m)) :
    Γ ⊢[PRAAx] cell (rightMap F G (succ m) (succ m) (succ m)) m j ≐ qmul s (cell G m j) := by
  refine ipra_chain [right_map_cell _ _ _ _ _ _ _ (Order.lt_succ_of_le (le_refl m)) hj,
    scalar_dot_succ F G m m j,qadd_congr ?_ (qmul_congr (pivot h) (.eqRefl _)),
    qzero_add _ (qmul_canonical _ _)]
  ipra_qsum_zero [hi] with [h] using [scalarDot,subst_scalarData,subst_finalBlock]
  exact ipra_chain [scalar_body_at _ _ _ _ _,qmul_congr (last_row h hi) (.eqRefl _),qmul_zero_left _]

theorem block_product (h : Γ ⊢[PRAAx] finalBlock F W s m) (g : Γ ⊢[PRAAx] finalBlock G V t m) :
    Γ ⊢[PRAAx] finalBlock (rightMap F G (succ m) (succ m) (succ m))
      (rightMap W V m m m) (qmul s t) m := by
  have hm := Order.lt_succ_of_le (le_refl (Γ := Γ) m)
  refine .andI ((product_row G h hm).eqTrans (qmul_congr (.eqRefl _) (pivot g)))
    (.andI ?_ (.andI ?_ ?_))
  · ipra_enter [hj] with [h,g] using [subst_cell,subst_rightMap,subst_finalBlock]
    exact ipra_chain [product_row _ h (Order.lt_succ_of_le (le_of_lt hj)),
      qmul_congr (.eqRefl _) (last_row g hj),qmul_zero_right _]
  · ipra_enter [hi] with [h,g,hm] using [subst_cell,subst_rightMap,subst_finalBlock]
    refine ipra_chain [right_map_cell _ _ _ _ _ _ _ (Order.lt_succ_of_le (le_of_lt hi)) hm,
      scalar_dot_succ _ _ _ _ _,qadd_congr ?_ (.eqRefl _),qzero_add _ (qmul_canonical _ _),
      qmul_congr (last_column h hi) (.eqRefl _),qmul_zero_left _]
    ipra_qsum_zero [hr] with [g] using [scalarDot,subst_scalarData,subst_finalBlock]
    exact ipra_chain [scalar_body_at _ _ _ _ _,qmul_congr (.eqRefl _) (last_column g hr),qmul_zero_right _]
  · unfold same row
    ipra_enter [hi,hj] with [h,g] using [subst_cell,subst_rightMap,subst_finalBlock]
    refine ipra_chain [right_map_cell _ _ _ _ _ _ _ (Order.lt_succ_of_le (le_of_lt hi))
      (Order.lt_succ_of_le (le_of_lt hj)),scalar_dot_succ _ _ _ _ _,
      qadd_congr (.eqRefl _) ((qmul_congr (.eqRefl _) (last_row g hj)).eqTrans (qmul_zero_right _)),
      qadd_zero_right _ (scalar_dot_canonical _ _ _ _ _),?_,← right_map_cell _ _ _ _ _ _ _ hi hj]
    ipra_qsum_congr [hr] with [h,g,hi,hj] using [scalarDot,subst_scalarData,subst_finalBlock]
    exact ipra_chain [scalar_body_at _ _ _ _ _,qmul_congr (interior h hi hr) (interior g hr hj),
      ← scalar_body_at _ _ _ _ _]

theorem block_gram (h : Γ ⊢[PRAAx] finalBlock F W s m) :
    Γ ⊢[PRAAx] finalBlock (gram F (succ m) (succ m)) (gram W m m) (qmul (point s) s) m :=
  block_product (block_adjoint h) h

#print axioms subst_finalBlock
#print axioms pivot
#print axioms last_row
#print axioms last_column
#print axioms interior
#print axioms block_adjoint
#print axioms product_row
#print axioms block_product
#print axioms block_gram

end LeanProofs.IPRA.Analysis.GaussianFinalBlock
