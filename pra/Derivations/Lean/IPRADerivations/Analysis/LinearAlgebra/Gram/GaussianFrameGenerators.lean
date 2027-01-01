import IPRADerivations.Analysis.LinearAlgebra.Gram.SpreadProjectionOnto
import IPRADerivations.Analysis.LinearAlgebra.Gram.GaussianFrameAction
import IPRADerivations.Analysis.LinearAlgebra.Gram.SpreadProjectorImage
import IPRADerivations.Analysis.RationalArithmetic.Complex.GaussianFieldTactics
import IPRADerivations.Analysis.RationalArithmetic.Spans.RankAndAnnihilators.GaussianRationalProperSpanWitness

/-! Compute the projection from any finite generating matrix.
Only its independent frame enters the inverse, but the
projector fixes every original column, including duplicates. -/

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
open GaussianRationalProperSpanWitness (unit subst_unit unit_dot)
open GaussianRationalRowElimination (rowDot dot_body_at subst_dotData)
open GaussianRationalRowSpan (vectorDot vector_dot_term)
open GaussianRationalRightMapRank (right_map_dot)
open LeanProofs.IPRA.Foundations.MasterCertificate (entry)

variable {n : ℕ} {Γ : List (Fm PTm n)}

namespace RegularFrame

private theorem swap (a b : PTm n) : Γ ⊢[PRAAx] qmul a b ≐ qmul b a := by ipra_gauss_eq

theorem unit_read (A N i j : PTm n) (hj : Γ ⊢[PRAAx] lt j N) :
    Γ ⊢[PRAAx] rowDot A N (unit N j) i ≐ recode (cell A i j) := by
  refine Prf.eqTrans ?_ (unit_dot N j (entry A i) hj)
  unfold vectorDot rowDot
  ipra_qsum_congr [ht] using [subst_dotData,subst_unit,GaussianRationalMonicReduction.subst_singleton]
  exact (dot_body_at _ _ _ _).eqTrans
    ((swap _ _).eqTrans (vector_dot_term _ _ _).eqSymm)

theorem generator (A M N i j : PTm n) (hA : Γ ⊢[PRAAx] shape A M N)
    (hi : Γ ⊢[PRAAx] lt i M) (hj : Γ ⊢[PRAAx] lt j N) :
    Γ ⊢[PRAAx] cell (rightMap (onto A M N) A M M N) i j ≐ recode (cell A i j) := by
  have c := SpreadOrthogonalProjector.product_canonical (onto A M N) A M M N i j hi hj
  refine (recode_eq _ c).eqSymm.eqTrans ((unit_read _ _ _ _ hj).eqSymm.eqTrans ?_)
  exact (right_map_dot _ _ _ _ _ _ _ hi).eqTrans
    ((SpreadProjectorImage.fixed_image _ _ _ _ _ hA hi).eqTrans (unit_read _ _ _ _ hj))

theorem projection (A M N : PTm n) (hA : Γ ⊢[PRAAx] shape A M N) :
    Γ ⊢[PRAAx] orthogonal (onto A M N) M :=
  SpreadProjectionPairing.of_onto A M N hA

theorem trace (A M N : PTm n) (hA : Γ ⊢[PRAAx] shape A M N) :
    Γ ⊢[PRAAx] SpreadMatrixTrace.tr (onto A M N) M ≐ GaussianRationalNaturalScale.naturalPoint (rank A M N) :=
  SpreadMatrixTrace.dimension _ _ _ (frame_shape _ _ _) (frame_rank _ _ _ hA)

theorem stable_onto (f : PTm 2) (A M N z : PTm n)
    (hf : Γ ⊢[PRAAx] boundedRange f M z) (h : Γ ⊢[PRAAx] stable f (onto A M N) A M N z) :
    Γ ⊢[PRAAx] stable f (onto A M N) (onto A M N) M M z :=
  stable_projection f (frame A M N) M _ z hf (stable_product f _ _ _ _ _ _ _ hf h)

#print axioms generator
#print axioms projection
#print axioms trace
#print axioms stable_onto

end RegularFrame

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadSplit
