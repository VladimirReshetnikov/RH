import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalReferenceGramEmptyRank

/-! Read an actual occupied cell of the family table. At stage and height zero
the seed is a singleton. With no columns its computed marking has width one. -/

set_option autoImplicit false
set_option maxHeartbeats 750000
set_option maxRecDepth 7000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalReferenceGram

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.SequenceComposition (length)
open TerminalSourceFamilyTable (familyAt family_at_zero seed_cell_length tableSize columns shape profile)
open TerminalBorderingColumns (columnCount input_column_count)
open TerminalFillingProductAction (fillingValid subst_fillingValid retainedFillingCount subst_retainedFillingCount)
open SourceCoefficientReductionSearch (searchResult subst_searchResult)
open SourceCoefficientReductionUniqueSource (source_search_result)
open SourceCoefficientReductionCellDiagram (cellDiagram cell_inputs_valid cell_filling_valid)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def blank : PTm n := shape zero zero zero zero

theorem blank_columns : Γ ⊢[PRAAx] columns (blank : PTm n) ≐ zero := by
  ipra_eval [columns,blank,shape]

theorem seed_index (S : PTm n) : Γ ⊢[PRAAx] lt zero (tableSize S) :=
  pw_one_le (Common.one_le_succ _) _

theorem seed_length (S : PTm n) :
    Γ ⊢[PRAAx] length (familyAt S zero zero) ≐ one :=
  (congrFst (family_at_zero S zero (seed_index S))).eqTrans
    ((seed_cell_length S zero).eqTrans (eqb_of_eq (.eqRefl _)))

theorem seed_search (S : PTm n) (width : Γ ⊢[PRAAx] columns S ≐ zero) :
    let D := cellDiagram S zero zero
    Γ ⊢[PRAAx] fillingValid D zero ⋏ searchResult D zero := by
  intro D
  have hc := seed_index (Γ := Γ) S
  have occ := le_congr (.eqRefl _) (seed_length S).eqSymm (le_refl (one : PTm n) (Γ := Γ))
  have fit := fits_of_entry S zero zero zero hc occ
  have hv := cell_filling_valid S zero zero zero fit
  have hs := source_search_result _ _ S zero zero zero (cell_inputs_valid S zero zero zero hc fit)
  have e : Γ ⊢[PRAAx] columnCount (profile S zero zero) ≐ zero :=
    (input_column_count _ _ _ _ _).eqTrans width
  ipra_rw [e] at hv using [subst_fillingValid]
  ipra_rw [e] at hs using [subst_searchResult]
  exact .andI hv hs

theorem seed_dimensions (S : PTm n) (width : Γ ⊢[PRAAx] columns S ≐ zero) :
    let D := cellDiagram S zero zero
    Γ ⊢[PRAAx] retainedFillingCount D (columns S) ≐ one ⋏ count D (columns S) ≐ one := by
  intro D
  have h := seed_search S width
  ipra_rw [width] using [subst_retainedFillingCount,subst_count]
  exact .andI (empty_rows D) (empty_count D h.andE₁ h.andE₂)

#print axioms blank_columns
#print axioms seed_index
#print axioms seed_length
#print axioms seed_search
#print axioms seed_dimensions

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalReferenceGram
