import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadBasisImageValue
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadBasisFibreAssignment
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadBasisFillingAction
import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalGridSubstitution

/-! The action of one matrix per colour on the increasing fillings
induces a rational substitution on the original coefficient table.
The substituted values are computed at each grid point. -/

set_option autoImplicit false
set_option maxHeartbeats 900000
set_option maxRecDepth 10500

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadColumnBasis

open_ipra
open LeanProofs.IPRA.Analysis
open GaussianPolynomialDeterminantTerms (cell subst_cell)
open GaussianPowerColumn (powerColumn subst_powerColumn)
open GaussianFillingAction (samples subst_samples samples_at monomialColumn subst_monomialColumn)
open GaussianRationalMatrixFiniteSums (scalarDot subst_scalarDot scalar_body_at subst_scalarData)
open RationalColumnEvaluation (evaluate subst_evaluate evaluate_at agrees subst_agrees)
open RationalRowSpanGaussianEmbedding (matrix matrix_lookup subst_matrix)
open RationalMatrixAlgebra
open SourceCoefficientReductionSearch (searchResult subst_searchResult)
open TerminalDiagramRadix (diagramRadix subst_diagramRadix diagramLabelCount subst_diagramLabelCount)
open TerminalFillingProductAction (fillingValid subst_fillingValid retainedFillingCount subst_retainedFillingCount)

variable {n : ℕ} {Γ : List (Fm PTm n)}
open LeanProofs.IPRA.Foundations.SequenceComposition (length subst_length)
open GaussianFillingAction (operator subst_operator updates subst_updates samples_update)
open GaussianRationalFiniteGridIdentity (gridPoint subst_gridPoint)
open RationalFillingAction (action subst_action lift subst_lift action_embeds)
open RationalGaussianProduct (at_cell)
open RationalColumnEvaluation (evaluate_mul belongs belongs_of_agrees gridImage)
open RationalFullRankSolver (fullColumns)
open TerminalReferenceGram (selected count full_of_cell)
open SourceCoefficientReductionCellDiagram (cellDiagram subst_cellDiagram)
open TerminalSourceFamilyTable (familyAt tableSize columns subst_columns subst_tableSize)
open TerminalSourceFamilyRowBounds (subst_familyAt)
open Short (powerLabels subst_powerLabels)
open FibreLabel (byColour subst_byColour assign)

theorem substitution_test (D d A z w : PTm n) (hs : Γ ⊢[PRAAx] searchResult D d)
    (hd : Γ ⊢[PRAAx] fillingValid D d)
    (h : Γ ⊢[PRAAx] updates D (lift D A d) (powerLabels D d z) w d) :
    let b := retainedFillingCount D d
    let s := width D d
    let U := image D d
    Γ ⊢[PRAAx] agrees (evaluate (matMul (action D A d) U b b s) (powerColumn z s) b s)
      (evaluate U (evaluations D d w) b s) b := by
  dsimp only
  unfold agrees
  ipra_enter [hi] with [hs,hd,h] using [subst_updates,subst_lift,subst_powerLabels,
    subst_searchResult,subst_fillingValid,subst_retainedFillingCount,subst_width,
    subst_cell,subst_evaluate,subst_matMul,subst_action,subst_image,subst_powerColumn,subst_evaluations]
  ipra_scope i sh Δ shifting [D,d,A,z,w]
  refine (evaluate_mul _ _ _ _ _ hi).eqTrans ((evaluate_at _ _ _ hi).eqTrans ?_)
  refine Prf.eqTrans ?_ ((samples_update hd h hi).eqTrans (image_samples w' hs hd hi).eqSymm)
  refine scalar_dot_congr_cells _ _ _ _ _ _ _ ?_ ?_
  · ipra_enter [hj] with [hd,hi] using [subst_fillingValid,subst_matrix,subst_action,
      subst_operator,subst_lift,subst_retainedFillingCount,subst_cell]
    ipra_scope j sh₂ Δ₂ shifting [D',d',A']
    exact (matrix_lookup _ _ _ _ _ hi hj).eqTrans (at_cell (action_embeds D'' A'' d'' hd) hi hj)
  · ipra_enter [hj] with [hs,hd] using [subst_searchResult,subst_fillingValid,subst_evaluate,subst_image,
      subst_samples,subst_powerColumn,subst_powerLabels,subst_retainedFillingCount,subst_width,subst_cell]
    exact image_powers _ hs hd hj

def coefficientMap (D d E : PTm n) :=
  let b := retainedFillingCount D d
  let s := width D d
  let G := RationalImageSection.section (selected D d) (integralSection D d) b (count D d) s
  matMul G (matMul E (image D d) b b s) s b s

variable (S q c A : PTm n) (hc : Γ ⊢[PRAAx] lt c (tableSize S))
  (ht : Γ ⊢[PRAAx] le one (length (familyAt S q c)))

include hc ht

theorem colour_grid :
    let D := cellDiagram S q c
    let d := columns S
    let E := action D (byColour S A) d
    let b := retainedFillingCount D d
    let s := width D d
    Γ ⊢[PRAAx] gridImage (matMul E (image D d) b b s) (image D d) b (horizon D d) s := by
  dsimp only
  unfold gridImage
  ipra_enter [htest] with [hc,ht] using [subst_tableSize,subst_familyAt,subst_length,
    RationalColumnEvaluation.subst_belongs,subst_matMul,subst_action,subst_cellDiagram,subst_columns,
    subst_byColour,subst_image,subst_retainedFillingCount,subst_width,subst_horizon,subst_evaluate,
    subst_powerColumn,subst_gridPoint]
  ipra_scope t sh Δ shifting [S,q,c,A]
  let z := gridPoint t
  let w := powerLabels (cellDiagram S' q' c') (columns S') z
  exact belongs_of_agrees (substitution_test _ _ (byColour S' A') z (assign S' q' c' A' w)
    (search_of_entry _ _ _ hc ht) (occupied_valid _ _ _ hc ht) (FibreLabel.updates S' q' c' A' w))

theorem colour_substitution :
    let D := cellDiagram S q c
    let d := columns S
    let E := action D (byColour S A) d
    Γ ⊢[PRAAx] substitutes D d E (coefficientMap D d E) := by
  intro D d E
  have hf : Γ ⊢[PRAAx] fullColumns (selected D d) (retainedFillingCount D d) (count D d) :=
    (full_of_cell S q c hc ht).andE₂.andE₂
  exact RationalColumnEvaluation.grid_substitution
    (RationalImageSection.section_law hf (section_identity D d (search_of_entry S q c hc ht)))
    (colour_grid S q c A hc ht)

#print axioms substitution_test
#print axioms colour_substitution

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadColumnBasis
