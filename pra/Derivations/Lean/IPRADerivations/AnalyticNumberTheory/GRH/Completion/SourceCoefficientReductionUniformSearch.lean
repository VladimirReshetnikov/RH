import IPRADerivations.Analysis.LinearAlgebra.Fillings.GaussianFillingBranchRoom
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SourceCoefficientReductionUniformLayout
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SourceCoefficientReductionUniqueSource

/-! # The marking search succeeds for paired uniform diagrams

The profile row does not enter the diagram shape. Choose zero and
use the packed column heights as the ordinal. The search returns
both valid marked rows and the integral witnesses. -/

set_option autoImplicit false
set_option maxHeartbeats 480000
set_option maxRecDepth 15000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.SourceCoefficientReductionUniformFibres

open_ipra
open LeanProofs.IPRA.Analysis
open GaussianFillingAction (assignedDimensions paired columns initialFilling)
open GaussianFillingBlocks (groups diagram tag tag_covers assigned diagram_heights)
open GaussianFillingBranch (initial_columns)
open SourceCoefficientReductionSearch (searchResult subst_searchResult)
open SourceCoefficientReductionUniqueSource (source_search_result)
open SpreadColumnBasis.Short (heights)
open SpreadMassFibers (covers)
open TerminalFillingProductAction (fillingValid)

variable {n : ℕ} {Γ : List (Fm PTm n)} {g : PTm 2} {D d M R y L : PTm n}

theorem paired_search (hd : Γ ⊢[PRAAx] fillingValid D d) (c : Γ ⊢[PRAAx] covers g d M y)
    (a : Γ ⊢[PRAAx] assignedDimensions g D (groups M R) d y)
    (h : Γ ⊢[PRAAx] heights D d L) (init : Γ ⊢[PRAAx] columns D d ≐ initialFilling D d) :
    Γ ⊢[PRAAx] searchResult (paired g D d R y) d := by
  have e := source_search_result _ _ _ _ _ _ (uniform_valid hd c a h init)
  ipra_rw [uniform_count] at e using [subst_searchResult]
  exact e

theorem diagram_search (f : PTm 2) (M y L R z : PTm n)
    (hd : Γ ⊢[PRAAx] fillingValid (diagram f M y L R z) (M*y)) :
    Γ ⊢[PRAAx] searchResult (paired tag (diagram f M y L R z) (M*y) R y) (M*y) :=
  paired_search hd (tag_covers _ _) (assigned f M y L R z)
    (diagram_heights f M y L R z) (initial_columns f M y L R z)

#print axioms paired_search
#print axioms diagram_search

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.SourceCoefficientReductionUniformFibres
