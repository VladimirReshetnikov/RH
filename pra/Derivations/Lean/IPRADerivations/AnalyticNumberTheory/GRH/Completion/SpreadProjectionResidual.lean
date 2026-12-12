import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadGramPythagoras

/-! Move a rectangular matrix through a difference. Only bounded
entry equality for the image of the subtrahend is needed. -/

set_option autoImplicit false
set_option maxHeartbeats 450000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadGramError

open_ipra
open LeanProofs.IPRA.Analysis
open GaussianRationalHorner (canonical canonical_congr qmul qadd)
open GaussianRationalMetric (qsub subst_qsub)
open GaussianRationalSyntheticDivision (qone)
open GaussianRationalFiniteSum (sum_canonical)
open GaussianRationalRightMapRank (rightMap subst_rightMap right_map_cell)
open SpreadMatrixTrace (same subst_same row read)

variable {n : ℕ} {Γ : List (Fm PTm n)}

private theorem isolate {x y z a : PTm n}
    (h : Γ ⊢[PRAAx] relation qone qone x y z) (hy : Γ ⊢[PRAAx] canonical y)
    (e : Γ ⊢[PRAAx] x ≐ a) : Γ ⊢[PRAAx] y ≐ qsub z a := by
  unfold relation at h
  have step : Γ ⊢[PRAAx] qsub (qadd x (qmul qone y)) x ≐ qsub (qmul qone z) a := by
    ipra_rw [h,e] using [subst_qsub]
  refine Prf.eqTrans ?_ (step.eqTrans ?_) <;> ipra_gauss_eq with [hy]

theorem apply_residual (Q Y A B L M d : PTm n)
    (ha : Γ ⊢[PRAAx] same (rightMap Q A L M d) B L d) :
    Γ ⊢[PRAAx] same (rightMap Q (residual Y A M d) L M d)
      (residual (rightMap Q Y L M d) B L d) L d := by
  unfold same
  ipra_enter [hi] with [ha] using [subst_same,subst_residual,subst_rightMap]
  unfold row
  ipra_enter [hj] with [hi,ha] using [subst_same,subst_residual,subst_rightMap]
  refine Prf.eqTrans ?_ (residual_at _ _ _ _ _ _ hi hj).eqSymm
  exact isolate (right_column _ _ _ _ _ _ _ hi hj)
    (canonical_congr (right_map_cell _ _ _ _ _ _ _ hi hj) (sum_canonical _ _ _)) (read ha hi hj)

#print axioms apply_residual

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadGramError
