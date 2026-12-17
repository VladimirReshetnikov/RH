import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadBasisRationalColumns
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadBasisShortColumn
import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalGaussianIntegerProduct
import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalEmbeddedLength

/-! The integral polynomial columns are short in the actual filling
metric. Their images are the increasing polynomial coefficients after
embedding, so no bound for the code of the filling enters the price. -/

set_option autoImplicit false
set_option maxHeartbeats 580000
set_option maxRecDepth 10000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadColumnBasis

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.SequenceComposition (length subst_length)
open GaussianPolynomialDeterminantTerms (cell subst_cell)
open GaussianRationalMetric (subst_bounded)
open GaussianRationalReciprocal (bound_congr)
open GaussianRationalSyntheticBounds (natCode)
open RationalEmbeddedLength (entries column)
open RationalGaussianEmbedding (embed subst_embed)
open RationalIndependentColumns (columnCap)
open RationalIntegralBlocks (integerRect integer_mul)
open RationalMatrixAlgebra (identityMat matMul subst_matMul)
open RationalMatrixTraceAndProjectors (metricGram)
open SourceCoefficientReductionCellDiagram (cellDiagram subst_cellDiagram)
open SourceCoefficientReductionPivotMember (heightTotal subst_heightTotal)
open TerminalFillingProductAction (retainedFillingCount subst_retainedFillingCount)
open TerminalSourceFamilyTable (familyAt tableSize columns subst_tableSize subst_columns)
open TerminalSourceFamilyRowBounds (subst_familyAt)
open TerminalReferenceGram (count selected subst_count subst_selected literal_integer)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def image (D d : PTm n) := matMul (selected D d) (generators D d)
  (retainedFillingCount D d) (count D d) (width D d)

ipra_subst image [subst_matMul,subst_selected,subst_generators,
  subst_retainedFillingCount,subst_count,subst_width]

theorem image_integer (D d : PTm n) :
    Γ ⊢[PRAAx] integerRect (image D d) (retainedFillingCount D d) (width D d) :=
  integer_mul (literal_integer _ _ _) (generators_integer D d)

theorem image_cell (D d i j : PTm n) (hi : Γ ⊢[PRAAx] lt i (retainedFillingCount D d))
    (hj : Γ ⊢[PRAAx] lt j (width D d)) :
    Γ ⊢[PRAAx] embed (cell (image D d) i j) ≐ cell (Short.expanded D d) i j :=
  RationalIntegerTable.product_cell (selected D d) (integral_cells D d) hi hj

variable (S q c : PTm n)

theorem image_bounds (hc : Γ ⊢[PRAAx] lt c (tableSize S))
    (ht : Γ ⊢[PRAAx] le one (length (familyAt S q c))) :
    let D := cellDiagram S q c
    let d := columns S
    Γ ⊢[PRAAx] entries (image D d) (retainedFillingCount D d) (width D d) (pw q (heightTotal S c)) := by
  intro D d
  unfold entries column
  ipra_enter [hj,hi] with [hc,ht] using [D,d,subst_length,subst_tableSize,subst_familyAt,
    subst_cellDiagram,subst_columns,subst_image,subst_width,subst_retainedFillingCount,
    subst_heightTotal,subst_cell,subst_embed,subst_bounded]
  ipra_scope [j,i] sh Δ
  exact bound_congr (image_cell _ _ _ _ hi hj).eqSymm (.eqRefl _) (.eqRefl _)
    (Short.expanded_bound (sh S) (sh q) (sh c) i j hc ht hi hj)

theorem generators_cap (hc : Γ ⊢[PRAAx] lt c (tableSize S))
    (ht : Γ ⊢[PRAAx] le one (length (familyAt S q c))) :
    let D := cellDiagram S q c
    let d := columns S
    let b := retainedFillingCount D d
    let k := count D d
    let H := pw q (heightTotal S c)
    Γ ⊢[PRAAx] columnCap (metricGram (identityMat b) (selected D d) b k)
      (generators D d) k (width D d) (natCode (b*(H*H))) :=
  RationalEmbeddedLength.cap (image_bounds S q c hc ht)

#print axioms image_integer
#print axioms image_cell
#print axioms generators_cap

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadColumnBasis
