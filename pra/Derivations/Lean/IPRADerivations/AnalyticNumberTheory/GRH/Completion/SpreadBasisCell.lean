import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadBasisAuxiliary
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalReferenceGramCell

/-! An occupied source cell supplies the spanning family of
coefficients used in the supplement. The only projection comparison
on the first block is with the original translates. -/

set_option autoImplicit false
set_option maxHeartbeats 460000
set_option maxRecDepth 7000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadColumnBasis

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.SequenceComposition (length)
open GaussianRationalRankNullityCriterion (rank)
open GaussianRationalRightMapRank (rightMap)
open GaussianRationalRowElimination (shape)
open SourceCoefficientReductionCellDiagram (cellDiagram subst_cellDiagram cell_inputs_valid)
open SourceCoefficientReductionSearch (searchResult subst_searchResult)
open SourceCoefficientReductionUniqueSource (source_search_result)
open TerminalBorderingColumns (columnCount input_column_count)
open TerminalReferenceGram (count fits_of_entry)
open TerminalSourceFamilyTable (familyAt tableSize columns profile)
open TerminalWeylCoefficientSplit (coefficientAgreement)

variable {n : ℕ} {Γ : List (Fm PTm n)}

variable (S q c : PTm n)

theorem search_of_entry (hc : Γ ⊢[PRAAx] lt c (tableSize S))
    (ht : Γ ⊢[PRAAx] le one (length (familyAt S q c))) :
    Γ ⊢[PRAAx] searchResult (cellDiagram S q c) (columns S) := by
  have fits := fits_of_entry S q c zero hc ht
  have e : Γ ⊢[PRAAx] columnCount (profile S zero c) ≐ columns S := input_column_count _ _ _ _ _
  ipra_rw [e.eqSymm] using [subst_searchResult,subst_cellDiagram]
  exact source_search_result _ _ S zero c q (cell_inputs_valid S zero c q hc fits)

theorem cell_rank (L Q R v A X m Y : PTm n)
    (hc : Γ ⊢[PRAAx] lt c (tableSize S)) (ht : Γ ⊢[PRAAx] le one (length (familyAt S q c)))
    (sy : Γ ⊢[PRAAx] shape Y R v)
    (hx : Γ ⊢[PRAAx] coefficientAgreement A (rightMap Q X v R m) v m) :
    let D := cellDiagram S q c
    let d := columns S
    let k := count D d
    (Γ ⊢[PRAAx] rank (rightMap Q L v R k) v k ≐ v) →
    (Γ ⊢[PRAAx] coefficientAgreement Y (supplemented D d L Q R v A X m) R v) →
    (Γ ⊢[PRAAx] rank Y R v ≐ v) := by
  intro D d k onto hy
  have hs := search_of_entry S q c hc ht
  have h := auxiliary_span D d L Q R v hs onto
  exact lifted_rank_of_readings _ _ _ _ _ _ _ _ _ _ sy h hx (auxiliary_projection D d L Q R v) hy

#print axioms search_of_entry
#print axioms cell_rank

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadColumnBasis
