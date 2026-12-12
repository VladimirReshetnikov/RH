import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadSplitBesselPrimeSquare

/-! The regular ideal acts on the columns to be discarded. Pass to
its complementary matrix on the given representation. Work with
an arbitrary rectangular table of columns. -/

set_option autoImplicit false
set_option maxHeartbeats 350000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadSplit.Bessel

open_ipra exports
open LeanProofs.IPRA.Analysis
open GaussianPolynomialDeterminantTerms (cell subst_cell)
open GaussianRationalRightMapRank (rightMap subst_rightMap right_map_cell)
open GaussianRationalSyntheticDivision (qone subst_qone qmul_congr)
open GaussianRationalHorner (qmul qadd canonical subst_qmul)
open GaussianRationalMetric (qsub subst_qsub)
open SpreadProjectionPairing (orthogonal)
open SpreadMatrixTrace (same subst_same read chain pre post flip)
open SpreadOrthogonalProjector (adjoint subst_adjoint adjoint_at gram subst_gram product_canonical)
open SpreadGramError (removed subst_removed residual_at unit_cells unit_star unit_right unit_at)
open SpreadGramError (relation subst_relation subst_residual subst_unitTable sub_congr)
open GaussianRationalSyntheticDivision (qadd_congr)
open GaussianRationalSyntheticCoefficientValues (qmul_recode_right)
open GaussianRationalMatrixFiniteSums (scalar_body_at subst_scalarData delta_body_at deltaSum)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def keep (L M : PTm n) := SpreadGramError.residual (SpreadGramError.unitTable M) L M M

ipra_subst keep [subst_residual,subst_unitTable]

theorem keep_at (L M i j : PTm n) (hi : Γ ⊢[PRAAx] lt i M) (hj : Γ ⊢[PRAAx] lt j M) :
    Γ ⊢[PRAAx] cell (keep L M) i j ≐ qsub (GaussianRationalFiberVandermonde.delta i j) (cell L i j) :=
  (residual_at _ _ _ _ i j hi hj).eqTrans (sub_congr (unit_at _ i j hi hj) (.eqRefl _))

private def keptColumn : PTm 2 := cell (fstT (var 1)) (var 0) (sndT (var 1))

private theorem kept_column_at (Y i j : PTm n) :
    Γ ⊢[PRAAx] inst2 keptColumn i (pairT Y j) ≐ cell Y i j := by
  ipra_eval [keptColumn,subst_cell]

theorem partition (L Y M d i j : PTm n)
    (hi : Γ ⊢[PRAAx] lt i M) (hj : Γ ⊢[PRAAx] lt j d) :
    Γ ⊢[PRAAx] relation qone qone (cell (rightMap L Y M M d) i j)
      (cell (rightMap (keep L M) Y M M d) i j) (cell Y i j) := by
  have e : Γ ⊢[PRAAx] qmul qone (deltaSum keptColumn M i (pairT Y j)) ≐ qmul qone (cell Y i j) :=
    (qmul_congr (.eqRefl _) (GaussianRationalMatrixFiniteSums.sum_delta _ _ _ _ hi)).eqTrans
      ((qmul_recode_right _ _).eqTrans (qmul_congr (.eqRefl _) (kept_column_at _ _ _)))
  ipra_rw [right_map_cell _ _ _ _ _ _ _ hi hj,right_map_cell _ _ _ _ _ _ _ hi hj]
    using [subst_relation]
  refine Prf.eqTrans ?_ e
  refine SpreadGramError.total _ _ _ _ _ _ _ _ _ ?_
  ipra_enter [hk] with [hi] using [subst_scalarData,subst_keep,subst_qone]
  unfold relation
  refine (qadd_congr (scalar_body_at _ _ _ _ _)
    (qmul_congr (.eqRefl _) ((scalar_body_at _ _ _ _ _).eqTrans
      (qmul_congr (keep_at _ _ _ _ hi hk) (.eqRefl _))))).eqTrans (Prf.eqTrans ?_
    (qmul_congr (.eqRefl _) ((delta_body_at _ _ _ _).eqTrans
      (qmul_congr (.eqRefl _) (kept_column_at _ _ _)))).eqSymm)
  ipra_gauss_eq

private theorem recover (x y z : PTm n) (hx : Γ ⊢[PRAAx] canonical x)
    (e : Γ ⊢[PRAAx] relation qone qone x y z) :
    Γ ⊢[PRAAx] qsub z y ≐ x := by
  unfold relation at e
  refine Prf.eqTrans ?_ ((sub_congr e.eqSymm (Prf.eqRefl y)).eqTrans ?_) <;>
    ipra_gauss_eq with [hx]

theorem removed_keep (L Y M d : PTm n) :
    Γ ⊢[PRAAx] same (removed (keep L M) Y M d) (rightMap L Y M M d) M d := by
  unfold same SpreadMatrixTrace.row
  ipra_enter [hi,hj] using [subst_removed,subst_keep,subst_rightMap,subst_cell]
  exact (residual_at _ _ _ _ _ _ hi hj).eqTrans
    (recover _ _ _ (product_canonical _ _ _ _ _ _ _ hi hj) (partition _ _ _ _ _ _ hi hj))

#print axioms keep_at
#print axioms partition
#print axioms removed_keep

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadSplit.Bessel
