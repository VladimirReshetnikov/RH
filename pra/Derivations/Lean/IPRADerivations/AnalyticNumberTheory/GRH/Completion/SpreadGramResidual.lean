import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadGramSplit

/-! The discarded columns are the entrywise difference Y − A.
Split a product against those columns on either side, including
the conjugation on the left factor. -/

set_option autoImplicit false
set_option maxHeartbeats 450000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadGramError

open_ipra
open LeanProofs.IPRA.Analysis
open GaussianPolynomialDeterminantTerms (cell subst_cell)
open GaussianRationalHorner (qmul subst_qmul)
open GaussianRationalMetric (qsub subst_qsub)
open GaussianRationalConjugation (point point_sub point_congr)
open GaussianRationalSyntheticDivision (qone subst_qone qmul_congr)
open GaussianRationalFiberVandermonde (table table_lookup subst_table)
open GaussianRationalMatrixFiniteSums (scalar_body_at subst_scalarData)
open GaussianRationalRightMapRank (rightMap subst_rightMap right_map_cell)
open SpreadOrthogonalProjector (adjoint subst_adjoint adjoint_at)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def residualEntry : PTm 3 :=
  qsub (cell (fstT (var 2)) (var 0) (var 1)) (cell (sndT (var 2)) (var 0) (var 1))

def residual (Y A M d : PTm n) := table residualEntry M d (pairT Y A)

ipra_subst residual

theorem residual_at (Y A M d i j : PTm n)
    (hi : Γ ⊢[PRAAx] lt i M) (hj : Γ ⊢[PRAAx] lt j d) :
    Γ ⊢[PRAAx] cell (residual Y A M d) i j ≐ qsub (cell Y i j) (cell A i j) := by
  refine (table_lookup residualEntry _ _ _ _ _ hi hj).eqTrans ?_
  ipra_eval [inst3,residualEntry,subst_qsub,subst_cell]

private theorem right_piece (x a y : PTm n) :
    Γ ⊢[PRAAx] relation qone qone (qmul x a) (qmul x (qsub y a)) (qmul x y) := by
  unfold relation
  ipra_gauss_eq

private theorem left_piece (x a y : PTm n) :
    Γ ⊢[PRAAx] relation qone qone (qmul a x) (qmul (qsub y a) x) (qmul y x) := by
  unfold relation
  ipra_gauss_eq

private theorem from_cells {a b c x y z : PTm n}
    (ea : Γ ⊢[PRAAx] a ≐ x) (eb : Γ ⊢[PRAAx] b ≐ y) (ec : Γ ⊢[PRAAx] c ≐ z)
    (e : Γ ⊢[PRAAx] relation qone qone x y z) :
    Γ ⊢[PRAAx] relation qone qone a b c := by
  ipra_rw [ea,eb,ec] using [subst_relation]
  exact e

theorem right_column {K : PTm n} (X Y A M d i j : PTm n)
    (hi : Γ ⊢[PRAAx] lt i K) (hj : Γ ⊢[PRAAx] lt j d) :
    Γ ⊢[PRAAx] relation qone qone (cell (rightMap X A K M d) i j)
      (cell (rightMap X (residual Y A M d) K M d) i j) (cell (rightMap X Y K M d) i j) := by
  refine from_cells (right_map_cell _ _ _ _ _ _ _ hi hj)
    (right_map_cell _ _ _ _ _ _ _ hi hj) (right_map_cell _ _ _ _ _ _ _ hi hj) ?_
  refine total _ _ _ _ _ _ _ _ _ ?_
  ipra_enter [hk] with [hj] using [subst_scalarData,subst_residual,subst_qone]
  exact from_cells (scalar_body_at _ _ _ _ _)
    ((scalar_body_at _ _ _ _ _).eqTrans (qmul_congr (.eqRefl _) (residual_at _ _ _ _ _ _ hk hj)))
    (scalar_body_at _ _ _ _ _) (right_piece _ _ _)

theorem left_column (X Y A M d i j : PTm n)
    (hi : Γ ⊢[PRAAx] lt i d) (hj : Γ ⊢[PRAAx] lt j d) :
    Γ ⊢[PRAAx] relation qone qone (cell (rightMap (adjoint A M d) X d M d) i j)
      (cell (rightMap (adjoint (residual Y A M d) M d) X d M d) i j)
      (cell (rightMap (adjoint Y M d) X d M d) i j) := by
  refine from_cells (right_map_cell _ _ _ _ _ _ _ hi hj)
    (right_map_cell _ _ _ _ _ _ _ hi hj) (right_map_cell _ _ _ _ _ _ _ hi hj) ?_
  refine total _ _ _ _ _ _ _ _ _ ?_
  ipra_enter [hk] with [hi] using [subst_scalarData,subst_residual,subst_adjoint,subst_qone]
  have e := (adjoint_at (residual (Syn.shift Y) (Syn.shift A) _ _) _ _ _ _ hk hi).eqTrans
    ((point_congr (residual_at _ _ _ _ _ _ hk hi)).eqTrans (point_sub _ _))
  exact from_cells ((scalar_body_at _ _ _ _ _).eqTrans
    (qmul_congr (adjoint_at _ _ _ _ _ hk hi) (.eqRefl _)))
    ((scalar_body_at _ _ _ _ _).eqTrans (qmul_congr e (.eqRefl _)))
    ((scalar_body_at _ _ _ _ _).eqTrans (qmul_congr (adjoint_at _ _ _ _ _ hk hi) (.eqRefl _)))
    (left_piece _ _ _)

#print axioms left_column
#print axioms right_column

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadGramError
