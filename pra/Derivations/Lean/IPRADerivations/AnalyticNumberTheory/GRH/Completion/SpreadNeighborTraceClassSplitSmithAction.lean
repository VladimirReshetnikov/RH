import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadNeighborTraceClassSplitSmithInverse

/-! Action on either side of the prime block. The modified last
column of its scaled inverse now has product equal to the unit
column, while all remaining columns retain their factor p. -/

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

open SpreadMatrixTrace (reverse_product)
open GaussianRationalMetric (qnegative)
open GaussianRationalConjugation (point_involution_canonical)
open GaussianRationalNaturalScale (naturalPoint)
open SpreadCodedCyclotomicGramInverse (primeBlock_mul_inv)
open SpreadCodedTowerHenselSeed (rightMap_scale_id_of_product_diagonal)

theorem double_adjoint (h : Γ ⊢[PRAAx] canonicalCells A u u) :
    Γ ⊢[PRAAx] same (adjoint (adjoint A u u) u u) A u u := by
  unfold same SpreadMatrixTrace.row
  ipra_enter [hi,hj] with [h] using [subst_adjoint,subst_canonicalCells]
  exact (adjoint_at _ _ _ _ _ hj hi).eqTrans ((point_congr (adjoint_at _ _ _ _ _ hi hj)).eqTrans
    (point_involution_canonical _ (canonical_at h hi hj)))

theorem left_action (h : Γ ⊢[PRAAx] canonicalCells A u u)
    (ht : Γ ⊢[PRAAx] lt t u) (hi : Γ ⊢[PRAAx] lt i u) (hj : Γ ⊢[PRAAx] lt j u) :
    Γ ⊢[PRAAx] cell (rightMap (adjoint (left u t) u u) A u u u) i j ≐
      qsub (cell A i j) (qmul (cell A t j) (qsub qone (delta t i))) := by
  let P := left u t
  let L := adjoint A u u
  have rev := chain (reverse_product L P u u u) (pre _ _ (double_adjoint h))
  have z := on_left L (adjoint_canonical _ _ _) ht hj hi
  have x := (point_congr (adjoint_at A u u i j hi hj)).eqTrans
    (point_involution_canonical _ (canonical_at h hi hj))
  have y := (point_congr (adjoint_at A u u t j ht hj)).eqTrans
    (point_involution_canonical _ (canonical_at h ht hj))
  exact (read rev hi hj).eqSymm.eqTrans ((adjoint_at _ _ _ _ _ hj hi).eqTrans
    ((point_congr z).eqTrans ((point_sub _ _).eqTrans (qsub_congr x
      ((point_mul _ _).eqTrans (qmul_congr y
        ((point_sub _ _).eqTrans (qsub_congr point_one (point_delta _ _)))))))))

theorem right_action (hp : Γ ⊢[PRAAx] le two p) (ht : Γ ⊢[PRAAx] lt t (pred p))
    (hi : Γ ⊢[PRAAx] lt i (pred p)) (hj : Γ ⊢[PRAAx] lt j (pred p)) :
    let m := pred p
    let v := naturalPoint p
    Γ ⊢[PRAAx] cell (rightMap (primeBlock p) (right p t) m m m) i j ≐
      qadd (qmul v (delta i j))
        (qmul (qadd (qmul v (delta i t)) (qnegative qone)) (qsub qzero (delta t j))) := by
  let m := pred p
  have eq := rightMap_scale_id_of_product_diagonal (primeBlock_mul_inv hp)
  have c := (read eq hi hj).eqTrans ((matScale_at _ _ _ _ _ _ hi hj).eqTrans
    (qmul_congr (.eqRefl _) (matId_at _ _ _ hi hj)))
  have d := (spike_right (primeBlock p) qzero ht hi hj).eqTrans
    (qmul_congr (primeBlock_cell_eq_sub hp hi ht) (.eqRefl _))
  exact (read (rightMap_add_right (primeBlock p) (primeInv p) (spike m t qzero) m m m)
    hi hj).eqTrans ((matAdd_at _ _ _ _ _ _ hi hj).eqTrans (qadd_congr c d))

#print axioms double_adjoint
#print axioms left_action
#print axioms right_action

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadNeighborSplitSmith
