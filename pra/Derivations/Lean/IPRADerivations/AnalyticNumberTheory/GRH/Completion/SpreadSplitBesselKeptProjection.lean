import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadSplitBesselKept

/-! The complementary operator on the ambient columns is a
self-adjoint projection. Idempotence follows by applying the
partition to the retained columns themselves. -/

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
open GaussianRationalHorner (canonical_congr)
open GaussianRationalConjugation (point_congr point_sub)
open GaussianRationalMetric (qsub_canonical)
open SpreadGramError (relation subst_relation sub_congr delta_star apply_residual
  subst_residual subst_unitTable)

variable {n : ℕ} {Γ : List (Fm PTm n)}

theorem keep_star (L M : PTm n) (hs : Γ ⊢[PRAAx] same (adjoint L M M) L M M) :
    Γ ⊢[PRAAx] same (adjoint (keep L M) M M) (keep L M) M M := by
  unfold same SpreadMatrixTrace.row
  ipra_enter [hi,hj] with [hs] using [subst_keep,subst_adjoint,subst_same,subst_cell]
  have h := (adjoint_at _ _ _ _ _ hj hi).eqSymm.eqTrans (read hs hi hj)
  exact (adjoint_at _ _ _ _ _ hj hi).eqTrans
    ((point_congr (keep_at _ _ _ _ hj hi)).eqTrans ((point_sub _ _).eqTrans
      ((sub_congr (delta_star _ _) h).eqTrans (keep_at _ _ _ _ hi hj).eqSymm)))

private theorem fixed (x y z : PTm n)
    (hy : Γ ⊢[PRAAx] canonical y) (hz : Γ ⊢[PRAAx] canonical z)
    (e : Γ ⊢[PRAAx] relation qone qone (qsub x x) y z) : Γ ⊢[PRAAx] y ≐ z := by
  unfold relation at e
  refine Prf.eqTrans ?_ (e.eqTrans ?_) <;> ipra_gauss_eq with [hy,hz]

theorem keep_projection (L M : PTm n) (h : Γ ⊢[PRAAx] orthogonal L M) :
    Γ ⊢[PRAAx] orthogonal (keep L M) M := by
  refine .andI (keep_star _ _ h.andE₁) ?_
  have a := apply_residual L (SpreadGramError.unitTable M) L L M M M h.andE₂
  have b := unit_right L M h.andE₁
  unfold same SpreadMatrixTrace.row
  ipra_enter [hi,hj] with [a,b] using [subst_keep,subst_same,subst_cell,subst_rightMap,
    subst_residual,subst_unitTable]
  have e := (read a hi hj).eqTrans
    ((residual_at _ _ _ _ _ _ hi hj).eqTrans (sub_congr (read b hi hj) (.eqRefl _)))
  have test := partition (Syn.shift (Syn.shift L))
    (keep (Syn.shift (Syn.shift L)) (Syn.shift (Syn.shift M))) _ _ _ _ hi hj
  ipra_rw [e] at test using [subst_relation]
  exact fixed _ _ _ (product_canonical _ _ _ _ _ _ _ hi hj)
    (canonical_congr (keep_at _ _ _ _ hi hj) (qsub_canonical _ _)) test

#print axioms keep_star
#print axioms keep_projection

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadSplit.Bessel
