import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadNeighborTraceClassSplitSmithFactors

/-! The elementary shear squares to zero after removing its
identity part. Multiplying the second basis by the first gives
the transpose of the inverse shear. -/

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

open GaussianRationalFiberVandermonde (table_scalar_shape)
open SpreadMatrixTrace (assoc reverse_product star)

theorem on_left (A : PTm n) (h : Γ ⊢[PRAAx] canonicalCells A u u)
    (ht : Γ ⊢[PRAAx] lt t u) (hi : Γ ⊢[PRAAx] lt i u) (hj : Γ ⊢[PRAAx] lt j u) :
    Γ ⊢[PRAAx] cell (rightMap A (left u t) u u u) i j ≐
      qsub (cell A i j) (qmul (cell A i t) (qsub qone (delta t j))) :=
  (read (rightMap_sub_right A (matId u) (spike u t qone) u u u) hi hj).eqTrans
    ((matSub_at _ _ _ _ _ _ hi hj).eqTrans
      (qsub_congr (read (rightMap_id_right A u u h) hi hj) (spike_right A qone ht hi hj)))

private theorem undo_cancel {d x y : PTm n} (hd : Γ ⊢[PRAAx] canonical d) :
    Γ ⊢[PRAAx] qsub (qadd d (qmul x (qsub qone y)))
      (qmul (qadd x (qmul x (qsub qone qone))) (qsub qone y)) ≐ d := by
  ipra_gauss_eq with [hd]

private theorem right_cancel (d x y : PTm n) :
    Γ ⊢[PRAAx] qsub (qadd (qadd d qone) (qmul x (qsub qzero y)))
      (qmul (qadd (qadd x qone) (qmul x (qsub qzero qone))) (qsub qone y)) ≐
      qadd d (qmul y (qsub qone x)) := by
  ipra_gauss_eq

theorem left_inverse (ht : Γ ⊢[PRAAx] lt t u) :
    Γ ⊢[PRAAx] same (rightMap (undo u t) (left u t) u u u) (matId u) u u := by
  unfold same SpreadMatrixTrace.row
  ipra_enter [hi,hj] with [ht] using [subst_rightMap,subst_left,subst_undo,subst_matId]
  ipra_scope [a,b] sh Δ shifting [u,t]
  refine (on_left (undo u' t') (matAdd_canonical _ _ _ _) ht hi hj).eqTrans
    (Prf.eqTrans ?_ (matId_at _ _ _ hi hj).eqSymm)
  ipra_rw [undo_at t' hi hj,undo_at t' hi ht,delta_equal t' t' (.eqRefl _),
    delta_symm_eq a t'] using [subst_qsub,subst_qmul,subst_qadd]
  exact undo_cancel (delta_canonical _ _)

theorem right_times_left (ht : Γ ⊢[PRAAx] lt t (pred p)) :
    let m := pred p
    Γ ⊢[PRAAx] same (rightMap (right p t) (left m t) m m m) (adjoint (undo m t) m m) m m := by
  unfold same SpreadMatrixTrace.row
  ipra_enter [hi,hj] with [ht] using [subst_rightMap,subst_right,subst_left,subst_undo,subst_adjoint]
  ipra_scope [a,b] sh Δ shifting [p,t]
  refine (on_left (right p' t') (matAdd_canonical _ _ _ _) ht hi hj).eqTrans
    (Prf.eqTrans ?_ (adjoint_at _ _ _ _ _ hj hi).eqSymm)
  have c := (point_congr (undo_at t' hj hi)).eqTrans
    ((point_add _ _).eqTrans (qadd_congr ((point_delta _ _).eqTrans (delta_symm_eq _ _))
      ((point_mul _ _).eqTrans (qmul_congr (point_delta _ _)
        ((point_sub _ _).eqTrans (qsub_congr point_one (point_delta _ _)))))))
  refine Prf.eqTrans ?_ c.eqSymm
  ipra_rw [right_at t' hi hj,right_at t' hi ht,delta_equal t' t' (.eqRefl _),
    delta_symm_eq a t'] using [subst_qsub,subst_qmul,subst_qadd]
  exact right_cancel _ _ _

theorem right_inverse (ht : Γ ⊢[PRAAx] lt t (pred p)) :
    let m := pred p
    Γ ⊢[PRAAx] same (rightMap (right p t) (back m t) m m m) (matId m) m m := by
  let m := pred p
  have h := reverse_pair (table_scalar_shape _ _ _ _) (left_inverse ht)
  exact chain (flip (assoc (right p t) (left m t) (adjoint (left m t) m m) m m m m))
    (chain (post _ _ (right_times_left ht)) (chain (flip (reverse_product _ _ _ _ _))
      (chain (star h) (adjoint_id m))))

#print axioms on_left
#print axioms left_inverse
#print axioms right_times_left
#print axioms right_inverse

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadNeighborSplitSmith
