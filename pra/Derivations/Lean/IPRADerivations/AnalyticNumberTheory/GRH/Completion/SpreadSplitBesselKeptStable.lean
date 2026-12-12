import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadSplitBesselKeptEnergy

/-! Commutation passes to the complementary operator and to a
product. The translating matrices need not have canonical entries. -/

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
open GaussianRationalSyntheticDivision (qadd_congr)
open GaussianRationalSyntheticCoefficientValues (qmul_recode_right)
open SpreadGramError (relation right_column sub_congr)
open SpreadMatrixTrace (assoc)
open SpreadInducedAction (commutes subst_commutes stable subst_stable right_at)

variable {n : ℕ} {Γ : List (Fm PTm n)}

private theorem match_parts {x y z t a b : PTm n}
    (h : Γ ⊢[PRAAx] relation qone qone x y a)
    (k : Γ ⊢[PRAAx] relation qone qone z t b)
    (e : Γ ⊢[PRAAx] x ≐ z) (f : Γ ⊢[PRAAx] qmul qone a ≐ qmul qone b)
    (hy : Γ ⊢[PRAAx] canonical y) (ht : Γ ⊢[PRAAx] canonical t) :
    Γ ⊢[PRAAx] y ≐ t := by
  unfold relation at h k
  have c := h.eqTrans (f.eqTrans (k.eqSymm.eqTrans (qadd_congr e.eqSymm (.eqRefl _))))
  refine Prf.eqTrans ?_ ((sub_congr c (Prf.eqRefl x)).eqTrans ?_) <;>
    ipra_gauss_eq with [hy,ht]

theorem keep_commutes (U L M : PTm n) (h : Γ ⊢[PRAAx] commutes U L M) :
    Γ ⊢[PRAAx] commutes U (keep L M) M := by
  unfold commutes same SpreadMatrixTrace.row
  ipra_enter [hi,hj] with [h] using [subst_keep,subst_rightMap,subst_cell,subst_commutes]
  exact match_parts (right_column _ _ _ _ _ _ _ hi hj) (partition _ _ _ _ _ _ hi hj)
    (read h hi hj) ((qmul_congr (.eqRefl _) (right_at _ _ _ _ _ _ (unit_cells _) hi hj)).eqTrans
      (qmul_recode_right _ _)) (product_canonical _ _ _ _ _ _ _ hi hj)
    (product_canonical _ _ _ _ _ _ _ hi hj)

theorem product_commutes (U P Q R M : PTm n)
    (hp : Γ ⊢[PRAAx] commutes U P M) (hq : Γ ⊢[PRAAx] commutes U Q M)
    (e : Γ ⊢[PRAAx] same R (rightMap P Q M M M) M M) :
    Γ ⊢[PRAAx] commutes U R M :=
  chain (pre U M e) (chain (flip (assoc U P Q M M M M))
    (chain (post Q M hp) (chain (assoc P U Q M M M M)
    (chain (pre P M hq) (chain (flip (assoc P Q U M M M M)) (post U M (flip e)))))))

theorem stable_product (U : PTm 2) (P Q R G M y : PTm n)
    (hp : Γ ⊢[PRAAx] stable U P G M y) (hq : Γ ⊢[PRAAx] stable U Q G M y)
    (e : Γ ⊢[PRAAx] same R (rightMap P Q M M M) M M) :
    Γ ⊢[PRAAx] stable U R G M y := by
  unfold stable
  ipra_enter [hg] with [hp,hq,e] using [subst_commutes,subst_stable,subst_same,subst_rightMap]
  refine product_commutes _ _ _ _ _ ?_ ?_ e
  · ipra_elim hp at (var 0) with [hg] using [stable,subst_commutes]
  · ipra_elim hq at (var 0) with [hg] using [stable,subst_commutes]

#print axioms keep_commutes
#print axioms product_commutes
#print axioms stable_product

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadSplit.Bessel
