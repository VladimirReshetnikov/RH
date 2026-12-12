import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadSplitFrameGenerators

/-! Check a translated column by finding it among the
original generators. The index may depend on the
translation and the chosen column. It need not be unique. -/

set_option autoImplicit false
set_option maxHeartbeats 430000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadSplit

open_ipra exports
open LeanProofs.IPRA.Analysis.GaussianRationalPermutationSum
  (contract subst_contract boundedRange inverseLaw subst_boundedRange subst_inverseLaw)
open LeanProofs.IPRA.Analysis
open GaussianPolynomialDeterminantTerms (cell subst_cell)
open GaussianRationalRowElimination (shape subst_shape)
open GaussianRationalRankNullityCriterion (rank subst_rank)
open GaussianRationalRightMapRank (rightMap right_map_cell subst_rightMap)
open GaussianRationalMatrixFiniteSums (scalar_body_at subst_scalarData)
open GaussianRationalFiberVandermonde (table table_lookup subst_table)
open GaussianRationalSyntheticDivision (qmul_congr)
open GaussianRationalPermutationSum (range_at inverse_at)
open SpreadOrthogonalProjector (projector subst_projector adjoint subst_adjoint adjoint_at dual subst_dual)
open SpreadMatrixTrace (same subst_same row subst_row read chain flip post pre assoc star reverse_product)
open SpreadProjectionPairing (orthogonal of_frame)
open SpreadProjectorSize (onto subst_onto)
open SpreadPivotCoordinates (frame frame_shape frame_rank subst_frame)
open GaussianTranslatedNonconstant (recode subst_recode recode_eq recode_congr)
open GaussianRationalHorner (canonical canonical_congr qmul)

variable {n : ℕ} {Γ : List (Fm PTm n)}

namespace RegularFrame

def equalColumns (U V M j k : PTm n) :=
  Fm.all (lt (var 0) (Syn.shift M) ⟶
    cell (Syn.shift U) (var 0) (Syn.shift j) ≐ cell (Syn.shift V) (var 0) (Syn.shift k))

ipra_subst equalColumns [Syn.subst_shift,Syn.shift_subst]

theorem matched_product (P U V M N i j k : PTm n)
    (hi : Γ ⊢[PRAAx] lt i M) (hj : Γ ⊢[PRAAx] lt j N) (hk : Γ ⊢[PRAAx] lt k N)
    (e : Γ ⊢[PRAAx] equalColumns U V M j k) :
    Γ ⊢[PRAAx] cell (rightMap P U M M N) i j ≐ cell (rightMap P V M M N) i k := by
  refine (right_map_cell _ _ _ _ _ _ _ hi hj).eqTrans (Prf.eqTrans ?_
    (right_map_cell _ _ _ _ _ _ _ hi hk).eqSymm)
  ipra_qsum_congr [ht] using [GaussianRationalMatrixFiniteSums.scalarDot,subst_scalarData]
  exact (scalar_body_at _ _ _ _ _).eqTrans
    ((qmul_congr (.eqRefl _) (e.allOpen.wk.impE ht)).eqTrans (scalar_body_at _ _ _ _ _).eqSymm)

theorem matched_generator (A B M N i j k : PTm n) (hA : Γ ⊢[PRAAx] shape A M N)
    (hi : Γ ⊢[PRAAx] lt i M) (hj : Γ ⊢[PRAAx] lt j N) (hk : Γ ⊢[PRAAx] lt k N)
    (e : Γ ⊢[PRAAx] equalColumns B A M j k) (c : Γ ⊢[PRAAx] canonical (cell A i k)) :
    Γ ⊢[PRAAx] cell (rightMap (onto A M N) B M M N) i j ≐ cell B i j := by
  have b : Γ ⊢[PRAAx] cell B i j ≐ cell A i k := by
    ipra_elim e at i with [hi] using [equalColumns,subst_cell]
  exact (matched_product _ _ _ _ _ _ _ _ hi hj hk e).eqTrans
    ((generator _ _ _ _ _ hA hi hk).eqTrans ((recode_eq _ c).eqTrans b.eqSymm))

#print axioms matched_product
#print axioms matched_generator

end RegularFrame

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadSplit
