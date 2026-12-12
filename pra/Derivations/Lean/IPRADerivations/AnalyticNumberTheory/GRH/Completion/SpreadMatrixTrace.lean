import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadProjectorDual
import IPRADerivations.Core.EvalTactics
import IPRADerivations.Foundations.BoundedInductTactic

/-! Cyclicity of the trace for rectangular Gaussian tables, and the
trace of the projection onto a full column frame. -/

set_option autoImplicit false
set_option maxHeartbeats 330000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadMatrixTrace

open_ipra
open LeanProofs.IPRA.Analysis
open GaussianPolynomialDeterminantTerms (cell subst_cell)
open GaussianRationalHorner (qmul subst_qmul)
open GaussianRationalSyntheticDivision (qone subst_qone qadd_congr)
open GaussianRationalPowerAlgebra (qmul_commutative)
open GaussianRationalNaturalScale (naturalPoint subst_naturalPoint natural_point_one natural_point_zero
  natural_point_add)
open GaussianRationalLagrangeCardinals (delta_equal)
open GaussianRationalFiniteSum (sum subst_sum)
open GaussianRationalFubini (rowFirst columnFirst row_sum_at column_sum_at row_entry column_entry)
open GaussianRationalRowElimination (shape subst_shape)
open GaussianRationalRankNullityCriterion (rank subst_rank)
open GaussianRationalMatrixFiniteSums (scalar_body_at subst_scalarData)
open GaussianRationalRightMapRank (rightMap right_map_cell subst_rightMap)
open SpreadOrthogonalProjector (dual subst_dual projector dual_at)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def diagonal : PTm 2 := cell (var 1) (var 0) (var 0)

def tr (A M : PTm n) := sum diagonal M A

ipra_subst tr

theorem diagonal_at (A i : PTm n) : inst2 diagonal i A = cell A i i := by
  simp [diagonal,inst2,subst_cell]

private def body : PTm 3 :=
  qmul (cell (fstT (var 2)) (var 0) (var 1)) (cell (sndT (var 2)) (var 1) (var 0))

private theorem body_at (A B i j : PTm n) :
    Γ ⊢[PRAAx] inst3 body i j (pairT A B) ≐ qmul (cell A i j) (cell B j i) := by
  ipra_eval [inst3,body,subst_cell,subst_qmul]

attribute [-simp] GaussianRationalFubini.row_sum_body_at GaussianRationalFubini.row_body_at in
private theorem rows (A B M N : PTm n) :
    Γ ⊢[PRAAx] tr (rightMap A B M N M) M ≐ rowFirst body M N (pairT A B) := by
  refine GaussianRationalFiniteSum.sum_congr_bounded _ _ _ _ _ ?_
  ipra_enter [hi] using [subst_rightMap]
  rw [diagonal_at]
  refine (right_map_cell _ _ _ _ _ _ _ hi hi).eqTrans
    (Prf.eqTrans ?_ (row_sum_at body _ _ _).eqSymm)
  refine GaussianRationalFiniteSum.sum_congr_bounded _ _ _ _ _ ?_
  ipra_enter [hj] using [subst_scalarData]
  exact (scalar_body_at _ _ _ _ _).eqTrans ((row_entry body _ _ _).eqTrans (body_at _ _ _ _)).eqSymm

attribute [-simp] GaussianRationalFubini.column_sum_body_at GaussianRationalFubini.column_body_at in
private theorem columns (A B M N : PTm n) :
    Γ ⊢[PRAAx] tr (rightMap B A N M N) N ≐ columnFirst body M N (pairT A B) := by
  refine GaussianRationalFiniteSum.sum_congr_bounded _ _ _ _ _ ?_
  ipra_enter [hj] using [subst_rightMap]
  rw [diagonal_at]
  refine (right_map_cell _ _ _ _ _ _ _ hj hj).eqTrans
    (Prf.eqTrans ?_ (column_sum_at body _ _ _).eqSymm)
  refine GaussianRationalFiniteSum.sum_congr_bounded _ _ _ _ _ ?_
  ipra_enter [hi] using [subst_scalarData]
  exact (scalar_body_at _ _ _ _ _).eqTrans ((qmul_commutative _ _).eqTrans
    ((column_entry body _ _ _).eqTrans (body_at _ _ _ _)).eqSymm)

theorem cyclic (A B M N : PTm n) :
    Γ ⊢[PRAAx] tr (rightMap A B M N M) M ≐ tr (rightMap B A N M N) N :=
  (rows _ _ _ _).eqTrans ((GaussianRationalFubini.fubini body _ _ _).eqTrans (columns _ _ _ _).eqSymm)

theorem ones (N : PTm n) : Γ ⊢[PRAAx] sum qone N zero ≐ naturalPoint N := by
  ipra_binduct_upto N using [subst_sum,subst_naturalPoint]
  · exact (GaussianRationalFiniteSum.sum_zero _ _).eqTrans natural_point_zero.eqSymm
  · ipra_step [ih,_hi] using [subst_sum,subst_naturalPoint]
    refine (GaussianRationalFiniteSum.sum_succ _ _ _).eqTrans
      ((qadd_congr ih ?_).eqTrans ((natural_point_add _ one).eqTrans ?_))
    · simp only [inst2,subst_qone]
      exact natural_point_one.eqSymm
    · ipra_congr (naturalPoint (var 0) : PTm 1) with [(succ_eq_add_one _).eqSymm]

theorem dimension (A M N : PTm n) (hA : Γ ⊢[PRAAx] shape A M N) (ha : Γ ⊢[PRAAx] rank A M N ≐ N) :
    Γ ⊢[PRAAx] tr (projector A M N) M ≐ naturalPoint N := by
  refine (cyclic A (dual A M N) M N).eqTrans (Prf.eqTrans ?_ (ones N))
  refine GaussianRationalFiniteSum.sum_congr_bounded _ _ _ _ _ ?_
  ipra_enter [hi] with [hA,ha] using [subst_shape,subst_rank,subst_rightMap,subst_dual]
  rw [diagonal_at]
  simpa only [inst2,subst_qone] using
    (dual_at _ _ _ _ _ hA ha hi hi).eqTrans (delta_equal _ _ (.eqRefl _))

#print axioms dimension

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadMatrixTrace
