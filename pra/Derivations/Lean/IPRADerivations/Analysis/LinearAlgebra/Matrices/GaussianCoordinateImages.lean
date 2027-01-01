import IPRADerivations.Analysis.LinearAlgebra.Matrices.GaussianMatrixOperations
import IPRADerivations.Analysis.LinearAlgebra.Matrices.GaussianRectangularIdentity
import IPRADerivations.Analysis.RationalArithmetic.FiniteSums.QSumTactics
import IPRADerivations.Analysis.RationalArithmetic.Spans.RankAndAnnihilators.GaussianRationalSpanRankBound
import IPRADerivations.Foundations.GeneratedModels.EnterTactic
import IPRADerivations.Foundations.SequenceLookupTactic

/-! # Bounding the number of coordinate vectors in an image

Suppose a matrix with m columns maps some input to each of the k
coordinate vectors. The inputs can be supplied one at a time. Transpose
the matrix and use each input as a row-span certificate for the identity.
This proves k ≤ m without a simultaneous choice of all the inputs. -/

set_option autoImplicit false
set_option maxHeartbeats 650000
set_option maxRecDepth 16000

namespace LeanProofs.IPRA.Analysis.GaussianCoordinateImages

open_ipra
open LeanProofs.IPRA.AnalyticNumberTheory.GRH
open LeanProofs.IPRA.Foundations.GeneratedModels (Generated theory)
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry sequence sequence_decode sequence_length)
open LeanProofs.IPRA.Foundations.ModelCompleteness (PRAModel)
open GaussianPolynomialDeterminantTerms (cell subst_cell)
open GaussianRationalFiberVandermonde (delta table_shape)
open GaussianRationalLagrangeCardinals (delta_symm)
open GaussianRationalMatrixFiniteSums (scalarDot scalar_body_at subst_scalarData)
open GaussianRationalPowerAlgebra (qmul_commutative)
open GaussianRationalRightMapRank (rightMap right_map_cell)
open GaussianRationalRowIndependence (transpose transpose_lookup subst_transpose)
open GaussianRationalRowSpan (membership subst_membership combinationAt combination_lookup
  column_body_at subst_columnData)
open GaussianRationalSpanRankBound (rowsInSpan rank_le_spanning_rows)
open GaussianRationalSyntheticDivision (qmul_congr)
open GaussianRationalTransposeRank (identity_rank)
open GaussianRationalValueEquality (equal_values_of_recode_equal subst_valueEqual)
open GaussianSuperellipticSubspaceFromSpan (hasCoefficients subst_hasCoefficients)
open GaussianTranslatedNonconstant (recode_congr)
open SpreadCodedMatrixAlgebra (matId matId_at matId_identityCells subst_matId)

variable {n : ℕ} {Γ : List (Fm PTm n)} {A m k Y i j : PTm n}

def entries (Y m : PTm n) := sequence (cell (var 1) (var 0) zero) m Y

ipra_subst entries

private theorem combination_eq (A Y k m : PTm n) (hi : Γ ⊢[PRAAx] lt i k) :
    Γ ⊢[PRAAx] combinationAt (transpose A k m) m (entries Y m) i ≐
      cell (rightMap A Y k m one) i zero := by
  refine Prf.eqTrans ?_ (right_map_cell _ _ _ _ _ _ _ hi (le_refl one)).eqSymm
  ipra_qsum_congr [ht] with [hi] using [combinationAt,scalarDot,subst_scalarData,
    subst_columnData,subst_transpose,subst_entries]
  ipra_scope t sh Δ shifting [Y,m]
  have e : Δ ⊢[PRAAx] entry (entries Y' m') t ≐ cell Y' t zero := by
    unfold entries
    ipra_seq ht [subst_cell]
  exact (column_body_at _ _ _ _).eqTrans ((qmul_congr e (transpose_lookup _ _ _ _ _ ht hi)).eqTrans
    ((qmul_commutative _ _).eqTrans (scalar_body_at _ _ _ _ _).eqSymm))

theorem bound (A k m : PTm n) (h : Γ ⊢[PRAAx] rowsInSpan (matId k) (transpose A k m) k m k) :
    Γ ⊢[PRAAx] le k m := by
  have s : Γ ⊢[PRAAx] GaussianRationalRowElimination.shape (matId k) k k := table_shape _ _ _ _
  exact le_congr (identity_rank _ _ s (matId_identityCells _)) (.eqRefl _)
    (rank_le_spanning_rows _ _ _ _ _ s h)

theorem dimension {M : PRAModel} {z : M.V} {A k m : PTm 1} (gen : Generated M z)
    (hit : ∀ j, lt j k ∈ theory M z → ∃ Y, ∀ i, lt i k ∈ theory M z →
      (cell (rightMap A Y k m one) i zero ≐ delta i j) ∈ theory M z) :
    le k m ∈ theory M z := by
  have span : rowsInSpan (matId k) (transpose A k m) k m k ∈ theory M z := by
    unfold rowsInSpan
    ipra_model_enter gen [j,hj] using [subst_hasCoefficients,subst_entry]
    obtain ⟨Y,read⟩ := hit j hj
    have mem : membership (transpose A k m) m k (entries Y m) (entry (matId k) j) ∈ theory M z := by
      unfold membership
      ipra_model_enter gen [i,hi] using [subst_valueEqual,subst_entry,GaussianRationalRowSpan.subst_rowCombination]
      ipra_derive [hi,hj,e := read i hi]
      apply equal_values_of_recode_equal
      apply recode_congr
      exact (matId_at k j i hj hi).eqTrans ((delta_symm j i).eqTrans
        ((combination_lookup _ _ _ _ _ hi).eqTrans ((combination_eq A Y k m hi).eqTrans e)).eqSymm)
    ipra_derive [mem]
    unfold hasCoefficients
    ipra_witness (entries Y m) using [subst_membership,Foundations.SequenceComposition.subst_length]
    exact .andI (sequence_length _ _ _) mem
  ipra_derive [span]
  exact bound A k m span

#print axioms subst_entries
#print axioms bound
#print axioms dimension

end LeanProofs.IPRA.Analysis.GaussianCoordinateImages
