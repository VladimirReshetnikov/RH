import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadNeighborTraceClassTensor

/-! The one-column array of ones presents the scalar p as
a Gram matrix. Repeat this column to obtain pI in variable
dimension without a square-root extraction. -/

set_option autoImplicit false
set_option maxHeartbeats 155000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadNeighborKronecker

open_ipra
open LeanProofs.IPRA.Analysis

open GaussianPolynomialDeterminantTerms (cell subst_cell)
open GaussianRationalFiberVandermonde (table subst_table table_lookup)
open GaussianRationalHorner (qmul subst_qmul)
open GaussianRationalSyntheticDivision (qmul_congr)
open GaussianRationalConjugation (point point_congr point_mul)
open GaussianRationalMatrixFiniteSums (scalarData scalarBody scalar_body_at subst_scalarData)
open SpreadNeighborRepeatedColumns (offset_lt)
open SpreadOrthogonalProjector (adjoint subst_adjoint adjoint_at gram subst_gram)
open SpreadMatrixTrace (same subst_same)
variable {n : ℕ} {Γ : List (Fm PTm n)} {a b m p i j k t : PTm n}

open GaussianRationalSyntheticDivision (qone subst_qone qone_canonical qadd_congr)
open GaussianRationalNaturalScale (naturalPoint subst_naturalPoint natural_point_zero
  natural_point_one natural_point_add)
open GaussianRationalFiniteSum (sum subst_sum sum_succ sum_zero)
open GaussianRationalRightMapRank (right_map_cell)

def ones (p : PTm n) := table (var 2) p one qone
def scalar (p : PTm n) := table (var 2) one one (naturalPoint p)
ipra_subst ones [subst_table,subst_qone]
ipra_subst scalar [subst_table,subst_naturalPoint]

theorem ones_at (hk : Γ ⊢[PRAAx] lt k p) (hi : Γ ⊢[PRAAx] lt i one) :
    Γ ⊢[PRAAx] cell (ones p) k i ≐ qone := by
  refine (table_lookup (var 2) _ _ _ _ _ hk hi).eqTrans ?_
  ipra_eval

theorem scalar_at (hi : Γ ⊢[PRAAx] lt i one) (hj : Γ ⊢[PRAAx] lt j one) (p : PTm n) :
    Γ ⊢[PRAAx] cell (scalar p) i j ≐ naturalPoint p := by
  refine (table_lookup (var 2) _ _ _ _ _ hi hj).eqTrans ?_
  ipra_eval

theorem point_step (p : PTm n) :
    Γ ⊢[PRAAx] naturalPoint (succ p) ≐ GaussianRationalHorner.qadd (naturalPoint p) qone := by
  ipra_rw [succ_eq_add_one p] using [subst_naturalPoint]
  exact (natural_point_add _ _).eqSymm.eqTrans (qadd_congr (.eqRefl _) natural_point_one)

theorem total (p : PTm n) : Γ ⊢[PRAAx] sum (var 1) p qone ≐ naturalPoint p := by
  ipra_induct p using [subst_sum,subst_qone,subst_naturalPoint]
  · exact (GaussianRationalFiniteSum.sum_zero _ _).eqTrans natural_point_zero.eqSymm
  · ipra_step [ih] using [subst_sum,subst_qone,subst_naturalPoint]
    refine (GaussianRationalFiniteSum.sum_succ _ _ _).eqTrans ?_
    refine Prf.eqTrans (qadd_congr ih ?_) (point_step _).eqSymm
    ipra_eval

theorem ones_frame (p : PTm n) :
    Γ ⊢[PRAAx] same (scalar p) (gram (ones p) p one) one one := by
  ipra_enter [hi,hj] using [subst_cell,subst_scalar,subst_ones,subst_gram]
  refine (scalar_at hi hj _).eqTrans ((total _).eqSymm.eqTrans (Prf.eqTrans ?_
    (right_map_cell _ _ _ _ _ _ _ hi hj).eqSymm))
  apply GaussianRationalFiniteSum.sum_congr_bounded
  ipra_enter [hk] with [hi,hj] using [subst_qone,subst_scalarData,subst_adjoint,subst_ones]
  apply Prf.eqSymm
  refine (term _ hk hi _).eqTrans ((qmul_congr ((point_congr (ones_at hk hi)).eqTrans
    GaussianRationalConjugation.point_one) (ones_at hk hj)).eqTrans
      ((GaussianReciprocalHorner.qmul_one_right _ qone_canonical).eqTrans ?_))
  ipra_eval

#print axioms ones_frame

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadNeighborKronecker
