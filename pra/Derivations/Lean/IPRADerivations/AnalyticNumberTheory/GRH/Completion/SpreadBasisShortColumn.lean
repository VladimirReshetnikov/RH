import IPRADerivations.Analysis.LinearAlgebra.Gram.SpreadBasisShortSquared
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadBasisShortDiagonal

/-! Apply the coefficient bound to a complete column of the expanded matrix. -/

set_option autoImplicit false
set_option maxHeartbeats 550000
set_option maxRecDepth 7000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadColumnBasis.Short

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.SequenceComposition (length subst_length)
open GaussianPolynomialDeterminantTerms (cell)
open GaussianRationalMetric (bounded)
open GaussianRationalReciprocal (bound_congr)
open GaussianTranslatedNonconstant (recode_eq)
open SourceCoefficientReductionCellDiagram (cellDiagram subst_cellDiagram)
open SourceCoefficientReductionPivotMember (heightTotal subst_heightTotal)
open SpreadOrthogonalProjector (product_canonical)
open TerminalFillingProductAction (retainedFillingCount subst_retainedFillingCount)
open TerminalSourceFamilyTable (familyAt tableSize columns subst_tableSize subst_columns)
open TerminalSourceFamilyRowBounds (subst_familyAt)
open TerminalReferenceGram (count selected)
open RationalRowSpanGaussianEmbedding (matrix)

variable {n : ℕ} {Γ : List (Fm PTm n)}

theorem expanded_bound (S q c i j : PTm n) (hc : Γ ⊢[PRAAx] lt c (tableSize S))
    (ht : Γ ⊢[PRAAx] le one (length (familyAt S q c))) :
    let D := cellDiagram S q c
    let d := columns S
    (Γ ⊢[PRAAx] lt i (retainedFillingCount D d)) → (Γ ⊢[PRAAx] lt j (width D d)) →
    (Γ ⊢[PRAAx] bounded (cell (expanded D d) i j) (pw q (heightTotal S c)) one) := by
  intro D d hi hj
  have e := (expansion D d i j (search_of_entry S q c hc ht) hi hj).eqSymm.eqTrans
    (recode_eq _ (product_canonical (matrix (selected D d) _ (count D d))
      (coefficients D d) _ (count D d) _ _ _ hi hj))
  exact bound_congr e (.eqRefl _) (.eqRefl _)
    (bounded_recode _ _ _ (le_refl one) (increasing_bound S q c i j hc ht hi hj))

theorem column_bound (S q c j : PTm n) (hc : Γ ⊢[PRAAx] lt c (tableSize S))
    (ht : Γ ⊢[PRAAx] le one (length (familyAt S q c))) :
    let D := cellDiagram S q c
    let d := columns S
    (Γ ⊢[PRAAx] lt j (width D d)) →
    (Γ ⊢[PRAAx] colBound (expanded D d) (retainedFillingCount D d) j (pw q (heightTotal S c))) := by
  intro D d hj
  ipra_enter [hi] with [hc,ht,hj] using [D,d,subst_expanded,subst_width,subst_heightTotal,
    subst_columns,subst_cellDiagram,subst_retainedFillingCount,subst_length,subst_familyAt,subst_tableSize]
  exact expanded_bound (Syn.shift S) (Syn.shift q) (Syn.shift c) (var 0) (Syn.shift j) hc ht hi hj

#print axioms expanded_bound
#print axioms column_bound

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadColumnBasis.Short
