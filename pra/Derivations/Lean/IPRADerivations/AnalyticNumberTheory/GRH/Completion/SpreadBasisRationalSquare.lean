import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadBasisRationalBounds
import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalSpanningBasis

/-! Select independent short coefficient columns in an occupied source
cell. The original filling measures their lengths and maps the square
basis into the ordinary integer lattice. -/

set_option autoImplicit false
set_option maxHeartbeats 600000
set_option maxRecDepth 10000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadColumnBasis

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.SequenceComposition (length)
open GaussianRationalSyntheticBounds (natCode)
open RationalFullRankSolver (fullColumns full_of_left_inverse gram_of_rank)
open RationalIdentityMetric (sym pivots)
open RationalIndependentColumns (columnCap spanningBasis subst_spanningBasis spanning_cap
  spanning_integer_image spanning_left_inverse)
open RationalIntegralBlocks (integerRect)
open RationalMatrixAlgebra (identityMat matMul subst_identityMat)
open RationalMatrixTraceAndProjectors (metricGram metricGram_symmetric subst_metricGram)
open RationalSymmetricFactorization (symmetric positivePivots)
open SourceCoefficientReductionCellDiagram (cellDiagram)
open SourceCoefficientReductionPivotMember (heightTotal)
open TerminalFillingProductAction (retainedFillingCount subst_retainedFillingCount)
open TerminalSourceFamilyTable (familyAt tableSize columns)
open TerminalReferenceGram (count selected full_of_cell subst_count subst_selected)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def square (D d : PTm n) := spanningBasis (generators D d) (count D d) (width D d)

def metric (D d : PTm n) :=
  let b := retainedFillingCount D d
  metricGram (identityMat b) (selected D d) b (count D d)

ipra_subst square [subst_spanningBasis,subst_generators,subst_count,subst_width]
ipra_subst metric [subst_metricGram,subst_identityMat,subst_retainedFillingCount,subst_selected,subst_count]

theorem short_square (S q c : PTm n) (hc : Γ ⊢[PRAAx] lt c (tableSize S))
    (ht : Γ ⊢[PRAAx] le one (length (familyAt S q c))) :
    let D := cellDiagram S q c
    let d := columns S
    let b := retainedFillingCount D d
    let k := count D d
    let B := square D d
    let G := metric D d
    let H := pw q (heightTotal S c)
    Γ ⊢[PRAAx] symmetric G k ⋏ positivePivots G k ⋏ fullColumns B k k ⋏
      integerRect (matMul (selected D d) B b k k) b k ⋏
      columnCap G B k k (natCode (b*(H*H))) := by
  intro D d b k B G H
  have span := generators_span D d (search_of_entry S q c hc ht)
  have inj : Γ ⊢[PRAAx] fullColumns (selected D d) b k :=
    (full_of_cell S q c hc ht).andE₂.andE₂
  exact .andI (metricGram_symmetric _ _ _ _ (sym b))
    (.andI (gram_of_rank _ _ _ _ (sym b) (pivots b) inj)
      (.andI (full_of_left_inverse (spanning_left_inverse span))
        (.andI (spanning_integer_image span (image_integer D d))
          (spanning_cap span (generators_cap S q c hc ht)))))

#print axioms short_square

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadColumnBasis
