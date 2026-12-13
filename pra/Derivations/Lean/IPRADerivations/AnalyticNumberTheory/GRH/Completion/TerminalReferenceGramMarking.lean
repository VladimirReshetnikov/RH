import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalReferenceGramSearch
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SourceCoefficientReductionSearch

/-! The outer marking search supplies both the row selection and the
coefficient codes for a reference filling. Its returned count is
the coordinate dimension, which can be smaller than the row count. -/

set_option autoImplicit false
set_option maxHeartbeats 550000
set_option maxRecDepth 7200

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalReferenceGram

open_ipra
open LeanProofs.IPRA.Analysis
open GaussianRationalRankNullityCriterion (rank)
open RationalRowSpanGaussianEmbedding (matrix)
open TerminalGeneratorFilling (filling)
open TerminalFillingProductAction (fillingValid retainedFillingCount subst_retainedFillingCount)
open TerminalFillingSearchProgram (diagramSearchWithComputedBounds subst_diagramSearchWithComputedBounds)
open TerminalFillingSourceMarkingSearch (diagramMarkingSearch)
open SourceCoefficientReductionSearch (searchResult)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def count (D d : PTm n) := sndT (diagramMarkingSearch D d)

def selected (D d : PTm n) :=
  let P := fstT (diagramMarkingSearch D d)
  literal (sndT (diagramSearchWithComputedBounds D P d (count D d)))
    (retainedFillingCount D d) (count D d)

ipra_subst count [diagramMarkingSearch]
ipra_subst selected [diagramMarkingSearch, subst_count, subst_diagramSearchWithComputedBounds,
  subst_retainedFillingCount, subst_literal]

def full (D d : PTm n) : Fm PTm n :=
  let b := retainedFillingCount D d
  let N := count D d
  let F := selected D d
  le N b ⋏ filling F b N (budget F b N) ⋏ rank (matrix F b N) b N ≐ N

ipra_subst full [subst_selected, subst_count, subst_retainedFillingCount, subst_budget]

theorem full_of_search (D d : PTm n)
    (hv : Γ ⊢[PRAAx] fillingValid D d) (hs : Γ ⊢[PRAAx] searchResult D d) :
    Γ ⊢[PRAAx] full D d := by
  let N := count D d
  let b := retainedFillingCount D d
  let F := selected D d
  have rk : Γ ⊢[PRAAx] rank (matrix F b N) b N ≐ N :=
    marked_rank D _ _ d N _ _ hv hs.andE₂.andE₁ hs.andE₂.andE₂
  exact .andI (le_congr rk (.eqRefl _) (GaussianRationalRankRowBound.rank_le_rows (matrix F b N) b N))
    (.andI (filling_bound F b N) rk)

#print axioms full_of_search

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalReferenceGram
