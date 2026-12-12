import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadNeighborTraceInterleavedIndex

/-! Reindex repeated primal and dual frames in coefficient
order. Pairing the reindexed columns reads exactly the
corresponding cell of the unpermuted product. -/

set_option autoImplicit false
set_option maxHeartbeats 250000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadNeighborObservation.Interleaved

open_ipra
open LeanProofs.IPRA.Analysis

open GaussianRationalRightMapRank (rightMap subst_rightMap right_map_cell)
open GaussianRationalRightInverseRank (identityCells subst_identityCells)
open GaussianPolynomialDeterminantTerms (cell subst_cell)
open GaussianScalarDeterminantLastRowProduct (cell_congr)
open SpreadOrthogonalProjector (gram subst_gram adjoint subst_adjoint adjoint_at)
open SpreadNeighborRepeatedColumns (copies subst_copies)
open SpreadNeighborRepeatedTrace (tile subst_tile tiles subst_tiles)
open SpreadNeighborGramFrame (frame diagonal)
open SpreadMatrixTrace (same subst_same)
variable {n : ℕ} {Γ : List (Fm PTm n)}

open GaussianRationalFiberVandermonde (table subst_table table_lookup)
open GaussianRationalMatrixFiniteSums (scalar_body_at subst_scalarData)
open GaussianRationalSyntheticDivision (qmul_congr)
open GaussianRationalConjugation (point_congr)

def readBody : PTm 3 :=
  let p := sndT (var 2)
  cell (fstT (var 2)) (var 0) (place (fstT p) (sndT p) (var 1))

def columns (H b f m : PTm n) :=
  table readBody (b*m) (f*m) (pairT (copies H b f m) (pairT f m))

ipra_subst columns [subst_table,subst_copies]

variable {f m b i j t : PTm n}

theorem read (H : PTm n) (ht : Γ ⊢[PRAAx] lt t (b*m)) (hi : Γ ⊢[PRAAx] lt i (f*m)) :
    Γ ⊢[PRAAx] cell (columns H b f m) t i ≐ cell (copies H b f m) t (place f m i) := by
  refine (table_lookup _ _ _ _ _ _ ht hi).eqTrans ?_
  change Γ ⊢[PRAAx] inst3 readBody t i (pairT (copies H b f m) (pairT f m)) ≐ _
  ipra_eval [readBody,subst_cell,subst_place]

def product (U H b f m : PTm n) :=
  rightMap (adjoint (columns U b f m) (b*m) (f*m)) (columns H b f m) (f*m) (b*m) (f*m)

theorem pairing (U H b : PTm n) (hm : Γ ⊢[PRAAx] le one m)
    (hi : Γ ⊢[PRAAx] lt i (f*m)) (hj : Γ ⊢[PRAAx] lt j (f*m)) :
    Γ ⊢[PRAAx] cell (product U H b f m) i j ≐
      cell (rightMap (adjoint (copies U b f m) (b*m) (f*m))
        (copies H b f m) (f*m) (b*m) (f*m)) (place f m i) (place f m j) := by
  have hp := inside hm hi
  refine (right_map_cell _ _ _ _ _ _ _ hi hj).eqTrans (Prf.eqTrans ?_
    (right_map_cell _ _ _ _ _ _ _ hp (inside hm hj)).eqSymm)
  refine GaussianRationalFiniteSum.sum_congr_bounded _ _ _ _ _ ?_
  ipra_enter [ht] with [hi,hj,hp] using [subst_scalarData,subst_adjoint,subst_columns,subst_place,subst_copies]
  exact (scalar_body_at _ _ _ _ _).eqTrans ((qmul_congr
    ((adjoint_at _ _ _ _ _ ht hi).eqTrans ((point_congr (read _ ht hi)).eqTrans
      (adjoint_at _ _ _ _ _ ht hp).eqSymm)) (read _ ht hj)).eqTrans (scalar_body_at _ _ _ _ _).eqSymm)

#print axioms pairing

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadNeighborObservation.Interleaved
