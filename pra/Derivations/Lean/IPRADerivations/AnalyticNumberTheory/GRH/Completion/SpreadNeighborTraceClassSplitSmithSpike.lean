import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadNeighborTraceClassSplitPartialLift

/-! An integer rank-one update supported on row t. Its right
action reads only column t, also for a one-dimensional block. -/

set_option autoImplicit false
set_option maxHeartbeats 520000
set_option maxRecDepth 6500

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadNeighborSplitSmith

open_ipra exports
open LeanProofs.IPRA.Analysis
open GaussianPolynomialDeterminantTerms (cell subst_cell)
open GaussianRationalRightMapRank (rightMap right_map_cell subst_rightMap)
open SpreadCodedMatrixAlgebra
open SpreadCodedKroneckerDeterminant
open SpreadOrthogonalProjector (adjoint adjoint_at subst_adjoint)
open SpreadMatrixTrace (same read chain pre post flip subst_same)
open GaussianRationalHorner (qmul subst_qmul qadd subst_qadd qzero subst_qzero canonical
  canonical_congr qmul_canonical qadd_canonical)
open GaussianRationalSyntheticDivision (qone subst_qone qmul_congr qadd_congr qsub_congr)
open GaussianRationalMetric (qsub subst_qsub qsub_canonical)
open GaussianRationalFiberVandermonde (table subst_table table_lookup delta subst_delta delta_canonical)
open GaussianRationalLagrangeCardinals (delta_equal delta_unequal)
open GaussianRationalConjugation (point point_add point_sub point_mul point_congr point_zero point_one)
open SpreadCodedCyclotomicGramInverse (point_delta delta_symm_eq isIntCell_delta primeBlock
  primeInv primeInv_at primeBlock_cell_eq_sub subst_primeBlock subst_primeInv)
open SpreadNeighborSplitChart

variable {n : ℕ} {Γ : List (Fm PTm n)} {p u t i j k w : PTm n} {A B C X Y : PTm n}

open GaussianRationalMatrixFiniteSums (sum_delta_canonical delta_body_at scalar_body_at subst_scalarData)

def spikeBody : PTm 3 :=
  qmul (delta (fstT (var 2)) (var 0)) (qsub (sndT (var 2)) (delta (fstT (var 2)) (var 1)))

def spike (u t w : PTm n) := table spikeBody u u (pairT t w)
ipra_subst spike [subst_table]

theorem spike_at (t w : PTm n) (hi : Γ ⊢[PRAAx] lt i u) (hj : Γ ⊢[PRAAx] lt j u) :
    Γ ⊢[PRAAx] cell (spike u t w) i j ≐ qmul (delta t i) (qsub w (delta t j)) := by
  refine (table_lookup spikeBody _ _ _ _ _ hi hj).eqTrans ?_
  ipra_eval [spikeBody]

theorem spike_int (u t : PTm n) (hw : Γ ⊢[PRAAx] isIntCell w) :
    Γ ⊢[PRAAx] integerCells (spike u t w) u := by
  unfold integerCells integerRow
  ipra_enter [hi,hj] with [hw] using [subst_spike,subst_isIntCell,subst_cell]
  exact isIntCell_congr (spike_at _ _ hi hj).eqSymm
    (isIntCell_qmul (isIntCell_delta _ _) (isIntCell_qadd hw (isIntCell_qnegative (isIntCell_delta _ _))))

private def term : PTm 2 :=
  qmul (cell (fstT (var 1)) (fstT (sndT (var 1))) (var 0)) (sndT (sndT (var 1)))

private theorem term_at (A i v k : PTm n) :
    Γ ⊢[PRAAx] inst2 term k (pairT A (pairT i v)) ≐ qmul (cell A i k) v := by
  ipra_eval [term]

theorem spike_right (A w : PTm n) (ht : Γ ⊢[PRAAx] lt t u)
    (hi : Γ ⊢[PRAAx] lt i u) (hj : Γ ⊢[PRAAx] lt j u) :
    Γ ⊢[PRAAx] cell (rightMap A (spike u t w) u u u) i j ≐
      qmul (cell A i t) (qsub w (delta t j)) := by
  let x := pairT A (pairT i (qsub w (delta t j)))
  have e := term_at (Γ := Γ) A i (qsub w (delta t j)) t
  have d := sum_delta_canonical term u t x ht (canonical_congr e (qmul_canonical _ _))
  refine (right_map_cell _ _ _ _ _ _ _ hi hj).eqTrans (Prf.eqTrans ?_ (d.eqTrans e))
  refine GaussianRationalFiniteSum.sum_congr_bounded _ _ _ _ _ ?_
  ipra_enter [hk] with [hj] using [x,subst_scalarData,subst_inst2,subst_spike,subst_delta,subst_qsub]
  refine (scalar_body_at _ _ _ _ _).eqTrans
    ((qmul_congr (.eqRefl _) (spike_at _ _ hk hj)).eqTrans ?_)
  refine Prf.eqTrans ?_ ((delta_body_at term _ _ _).eqTrans
    (qmul_congr (.eqRefl _) (term_at _ _ _ _))).eqSymm
  ipra_gauss_eq

#print axioms spike_at
#print axioms spike_int
#print axioms spike_right

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadNeighborSplitSmith
