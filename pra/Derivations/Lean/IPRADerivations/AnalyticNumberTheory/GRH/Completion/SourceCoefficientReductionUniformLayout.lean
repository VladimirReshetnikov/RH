import IPRADerivations.Analysis.LinearAlgebra.Fillings.GaussianFillingHeightWord
import IPRADerivations.Analysis.LinearAlgebra.Fillings.GaussianFillingPairedPrefix
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SourceCoefficientReductionUniformFibres

/-! # Uniform diagrams as inputs to the marking search

Pack the original heights into the table ordinal. The paired diagram
has the same heights and selectors, and its source rows are precisely
those prescribed by the row and column colours. -/

set_option autoImplicit false
set_option maxHeartbeats 780000
set_option maxRecDepth 26000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.SourceCoefficientReductionUniformFibres

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry)
open GaussianFillingAction (assignedDimensions subst_assignedDimensions paired subst_paired paired_height
  paired_valid paired_prefix paired_initial uniformFibres subst_uniformFibres diagramOrdinal
  subst_diagramOrdinal diagramOrdinal_lt diagramOrdinal_at initialFilling subst_initialFilling)
open GaussianFillingBlocks (groups subst_groups)
open SourceCoefficientReductionInvariant (sourceInputsValid)
open SpreadColumnBasis.Short (heights subst_heights)
open SpreadMassFibers (covers subst_covers)
open TerminalBorderingColumns (columnCount subst_columnCount heightAt subst_heightAt input_height_at
  input_column_count)
open TerminalFillingMarkedPairedRows (subst_originalSourcePairs)
open TerminalFillingProductAction (fillingValid subst_fillingValid height subst_height)
open TerminalSourceFamilyTable (profile subst_profile tableSize)
open TerminalSourceHeightWords (subst_decodedHeights subst_heightSpace)
open TerminalSourceRawBranchLayout (tableDiagramShape)

variable {n : ℕ} {Γ : List (Fm PTm n)} {g : PTm 2} {D d M R y L k : PTm n}

theorem uniform_count (g : PTm 2) (d M R y L u : PTm n) :
    Γ ⊢[PRAAx] columnCount (profile (uniformShape g d M R y L) zero u) ≐ d :=
  (input_column_count _ _ _ _ _).eqTrans (uniform_columns g d M R y L)

theorem uniform_ordinal_lt (g : PTm 2) (M R y : PTm n) (h : Γ ⊢[PRAAx] heights D d L) :
    Γ ⊢[PRAAx] lt (diagramOrdinal D d L) (tableSize (uniformShape g d M R y L)) := by
  unfold tableSize
  ipra_rw [uniform_horizon,uniform_columns] using [subst_heightSpace]
  exact diagramOrdinal_lt h

theorem uniform_height (g : PTm 2) (M R y : PTm n) (h : Γ ⊢[PRAAx] heights D d L)
    (hk : Γ ⊢[PRAAx] lt k d) :
    let p := profile (uniformShape g d M R y L) zero (diagramOrdinal D d L)
    Γ ⊢[PRAAx] height (entry (paired g D d R y) k) ≐ heightAt p k := by
  dsimp only [profile]
  refine ipra_chain [paired_height (D := D) g R y hk,← diagramOrdinal_at h hk,?_,← input_height_at _ _ _ _ _ k]
  ipra_rw [uniform_horizon,uniform_columns] using [subst_entry,subst_decodedHeights]

theorem uniform_layout (c : Γ ⊢[PRAAx] covers g d M y)
    (a : Γ ⊢[PRAAx] assignedDimensions g D (groups M R) d y)
    (h : Γ ⊢[PRAAx] heights D d L)
    (init : Γ ⊢[PRAAx] GaussianFillingAction.columns D d ≐ initialFilling D d) :
    let p := profile (uniformShape g d M R y L) zero (diagramOrdinal D d L)
    Γ ⊢[PRAAx] tableDiagramShape (paired g D d R y) (uniformFibres g d R y) p := by
  dsimp only [tableDiagramShape]
  ipra_enter [hk] with [c,a,h,init] using [subst_covers,subst_assignedDimensions,subst_groups,
    subst_heights,GaussianFillingAction.subst_columns,subst_initialFilling,subst_paired,
    subst_uniformFibres,subst_originalSourcePairs,subst_height,subst_entry,subst_heightAt,
    subst_profile,subst_columnCount,subst_uniformShape,subst_diagramOrdinal]
  have hj := lt_congr (.eqRefl _) (uniform_count g _ _ _ _ _ _) hk
  exact .andI (.andI (paired_prefix c a hj) (paired_initial g _ _ init hj)) (uniform_height g _ _ _ h hj)

theorem uniform_valid (hd : Γ ⊢[PRAAx] fillingValid D d) (c : Γ ⊢[PRAAx] covers g d M y)
    (a : Γ ⊢[PRAAx] assignedDimensions g D (groups M R) d y)
    (h : Γ ⊢[PRAAx] heights D d L)
    (init : Γ ⊢[PRAAx] GaussianFillingAction.columns D d ≐ initialFilling D d) :
    Γ ⊢[PRAAx] sourceInputsValid (paired g D d R y) (uniformFibres g d R y)
      (uniformShape g d M R y L) zero (diagramOrdinal D d L) (M*R) := by
  refine .andI (uniform_ordinal_lt g M R y h) (.andI ?_ (.andI (uniform_layout c a h init)
    (.andI (paired_complete L c a) (paired_sound L c a))))
  ipra_rw [uniform_count] using [subst_fillingValid]
  exact paired_valid g R y hd

#print axioms uniform_count
#print axioms uniform_ordinal_lt
#print axioms uniform_height
#print axioms uniform_layout
#print axioms uniform_valid

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.SourceCoefficientReductionUniformFibres
