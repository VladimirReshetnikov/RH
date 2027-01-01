import IPRADerivations.Analysis.LinearAlgebra.Gram.GaussianPullbackAdjoint
import IPRADerivations.Analysis.RationalArithmetic.FiniteSums.QSumTactics
import IPRADerivations.Core.Chain

/-! # Gram entries with the final basis vector as first column

For F = [0 W; 1 0] the Gram matrix is the diagonal sum of 1 and
the Gram matrix of W. Splitting off the last summand keeps the
calculation valid also when W has size zero. -/

set_option autoImplicit false
set_option maxHeartbeats 500000
set_option maxRecDepth 14000

namespace LeanProofs.IPRA.Analysis.GaussianFrontGram

open_ipra
open LeanProofs.IPRA.AnalyticNumberTheory.GRH
open GaussianPolynomialDeterminantTerms (cell subst_cell)
open GaussianRationalConjugation (point_congr point_one point_zero)
open GaussianRationalHorner (qzero subst_qzero qmul qmul_canonical)
open GaussianRationalMatrixFiniteSums (scalarDot subst_scalarData scalar_body_at scalar_dot_succ
  scalar_dot_canonical)
open GaussianRationalRightMapRank (right_map_cell)
open GaussianRationalSyntheticDivision (qone subst_qone qone_canonical qzero_add qadd_congr
  qmul_congr qmul_zero_left qmul_zero_right)
open GaussianReciprocalHorner (qadd_zero_right qmul_one_right)
open SpreadMatrixTrace (read chain reverse_product)
open SpreadNeighborPullAdjoint (absorb)
open SpreadOrthogonalProjector (adjoint subst_adjoint adjoint_at gram)

variable {n : ℕ} {Γ : List (Fm PTm n)} {F W m i j : PTm n}

def frontRow (F W m i : PTm n) :=
  Fm.all (lt (var 0) (Syn.shift m) ⟶
    cell (Syn.shift F) (Syn.shift i) (succ (var 0)) ≐ cell (Syn.shift W) (Syn.shift i) (var 0))

def frontBlock (F W m : PTm n) :=
  cell F m zero ≐ qone ⋏
  Fm.all (lt (var 0) (Syn.shift m) ⟶ cell (Syn.shift F) (var 0) zero ≐ qzero) ⋏
  Fm.all (lt (var 0) (Syn.shift m) ⟶ cell (Syn.shift F) (Syn.shift m) (succ (var 0)) ≐ qzero) ⋏
  Fm.all (lt (var 0) (Syn.shift m) ⟶ frontRow (Syn.shift F) (Syn.shift W) (Syn.shift m) (var 0))

ipra_subst frontRow [subst_cell]
ipra_subst frontBlock [subst_cell,subst_qzero,subst_qone,subst_frontRow]

theorem pivot (h : Γ ⊢[PRAAx] frontBlock F W m) : Γ ⊢[PRAAx] cell F m zero ≐ qone :=
  h.andE₁

theorem first_zero (h : Γ ⊢[PRAAx] frontBlock F W m) (hi : Γ ⊢[PRAAx] lt i m) :
    Γ ⊢[PRAAx] cell F i zero ≐ qzero := by
  have e := h.andE₂.andE₁
  ipra_elim e at i with [hi] using [subst_cell,subst_qzero]

theorem last_zero (h : Γ ⊢[PRAAx] frontBlock F W m) (hj : Γ ⊢[PRAAx] lt j m) :
    Γ ⊢[PRAAx] cell F m (succ j) ≐ qzero := by
  have e := h.andE₂.andE₂.andE₁
  ipra_elim e at j with [hj] using [subst_cell,subst_qzero]

theorem interior (h : Γ ⊢[PRAAx] frontBlock F W m)
    (hi : Γ ⊢[PRAAx] lt i m) (hj : Γ ⊢[PRAAx] lt j m) :
    Γ ⊢[PRAAx] cell F i (succ j) ≐ cell W i j := by
  have e := h.andE₂.andE₂.andE₂
  have r : Γ ⊢[PRAAx] frontRow F W m i := by ipra_elim e at i with [hi] using [subst_frontRow]
  ipra_elim r at j with [hj] using [frontRow,subst_cell]

private theorem first_row (h : Γ ⊢[PRAAx] frontBlock F W m) (hj : Γ ⊢[PRAAx] lt j (succ m)) :
    Γ ⊢[PRAAx] cell (gram F (succ m) (succ m)) zero j ≐ qmul qone (cell F m j) := by
  let T := adjoint F (succ m) (succ m)
  have hz := Common.one_le_succ (Γ := Γ) m
  have p : Γ ⊢[PRAAx] cell T zero m ≐ qone :=
    ipra_chain [adjoint_at _ _ _ _ _ (Order.lt_succ_of_le (le_refl m)) hz,
      point_congr (pivot h),point_one]
  refine ipra_chain [right_map_cell T F _ _ _ _ _ hz hj,scalar_dot_succ T F m zero j,
    qadd_congr ?_ (qmul_congr p (.eqRefl _)),qzero_add _ (qmul_canonical _ _)]
  ipra_qsum_zero [hi] with [h,hz] using [T,scalarDot,subst_scalarData,subst_adjoint,subst_frontBlock]
  have e := ipra_chain [adjoint_at _ _ _ _ _ (Order.lt_succ_of_le (le_of_lt hi)) hz,
    point_congr (first_zero h hi),point_zero]
  exact ipra_chain [scalar_body_at _ _ _ _ _,qmul_congr e (.eqRefl _),qmul_zero_left _]

theorem gram_pivot (h : Γ ⊢[PRAAx] frontBlock F W m) :
    Γ ⊢[PRAAx] cell (gram F (succ m) (succ m)) zero zero ≐ qone :=
  ipra_chain [first_row h (Common.one_le_succ m),qmul_congr (.eqRefl _) (pivot h),
    qmul_one_right _ qone_canonical]

theorem gram_first (h : Γ ⊢[PRAAx] frontBlock F W m) (hj : Γ ⊢[PRAAx] lt j m) :
    Γ ⊢[PRAAx] cell (gram F (succ m) (succ m)) zero (succ j) ≐ qzero :=
  ipra_chain [first_row h (Order.lt_succ_of_le hj),qmul_congr (.eqRefl _) (last_zero h hj),
    qmul_zero_right _]

theorem gram_first_column (h : Γ ⊢[PRAAx] frontBlock F W m) (hi : Γ ⊢[PRAAx] lt i m) :
    Γ ⊢[PRAAx] cell (gram F (succ m) (succ m)) (succ i) zero ≐ qzero := by
  let T := adjoint F (succ m) (succ m)
  have self := chain (reverse_product (Γ := Γ) T F (succ m) (succ m) (succ m))
    (absorb T F (succ m) (succ m) (succ m))
  have hz := Common.one_le_succ (Γ := Γ) m
  have hs := Order.lt_succ_of_le hi
  exact ipra_chain [← read self hs hz,adjoint_at _ _ _ _ _ hz hs,point_congr (gram_first h hi),point_zero]

theorem gram_interior (h : Γ ⊢[PRAAx] frontBlock F W m)
    (hi : Γ ⊢[PRAAx] lt i m) (hj : Γ ⊢[PRAAx] lt j m) :
    Γ ⊢[PRAAx] cell (gram F (succ m) (succ m)) (succ i) (succ j) ≐ cell (gram W m m) i j := by
  let T := adjoint F (succ m) (succ m)
  have hs := Order.lt_succ_of_le hi
  refine ipra_chain [right_map_cell T F _ _ _ _ _ hs (Order.lt_succ_of_le hj),
    scalar_dot_succ T F m (succ i) (succ j),
    qadd_congr (.eqRefl _) ((qmul_congr (.eqRefl _) (last_zero h hj)).eqTrans (qmul_zero_right _)),
    qadd_zero_right _ (scalar_dot_canonical _ _ _ _ _),?_,← right_map_cell (adjoint W m m) W m m m i j hi hj]
  ipra_qsum_congr [hr] with [h,hi,hj,hs] using [T,scalarDot,subst_scalarData,subst_adjoint,subst_frontBlock]
  have e := ipra_chain [adjoint_at _ _ _ _ _ (Order.lt_succ_of_le (le_of_lt hr)) hs,
    point_congr (interior h hr hi),← adjoint_at _ _ _ _ _ hr hi]
  exact ipra_chain [scalar_body_at _ _ _ _ _,qmul_congr e (interior h hr hj),← scalar_body_at _ _ _ _ _]

#print axioms subst_frontRow
#print axioms subst_frontBlock
#print axioms pivot
#print axioms first_zero
#print axioms last_zero
#print axioms interior
#print axioms gram_pivot
#print axioms gram_first
#print axioms gram_first_column
#print axioms gram_interior

end LeanProofs.IPRA.Analysis.GaussianFrontGram
