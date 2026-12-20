import IPRADerivations.AnalyticNumberTheory.GRH.Terminal.Source.Geometry.TerminalSourceDiagramComputedBasis
import IPRADerivations.Foundations.StandardModel.RadixWords
import IPRADerivations.Foundations.StandardModel.StandardNumeralEvaluation

/-!
# Construct the certified source profile from the finite diagram itself

The column heights are the digits of a fixed-radix word. Its horizon is
one more than the maximum original height, including when the column
set is empty. Number a colour by its first position in the finite
list of original row and column colours.
-/

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalSourceDiagramComputedSearch

open_ipra exports
open LeanProofs.IPRA.AnalyticNumberTheory.Riemann.RiemannIPRA (termValue naturalTerms_sound)
open LeanProofs.IPRA.Foundations.MasterCertificate (entry)
open LeanProofs.IPRA.Foundations.RuntimePermutationWords (data digit digitBody)
open LeanProofs.IPRA.Foundations.RadixWords (eval_digit ofFn_digits)
open TerminalSourceDiagram (PrefixDiagram Assignment sourceDiagramCode)
open TerminalSourceDiagramComputedRows (CertifiedProfile)
open TerminalSourceDiagramComputedBasis (prove_computed_prefix_diagram_marking_search_at_numerals)
open TerminalFillingSourceMarkingSearch (diagramMarkingSearchResult)
open TerminalSourceHeightWords (decodedHeights heightRadix decoded_heights_bounded decoded_height_at)
open TerminalRecursiveSourceFamily (SourceShape assignment heightAtCode rowColour columnColour)
open TerminalSignedTableReading (vectorCode vector_entry)
open StandardArithmetic (eval_succ holds_lt)
open LeanProofs.IPRA.Foundations.StandardNumeralEvaluation (eval_num)

open scoped Fm BigOperators

set_option autoImplicit false
set_option maxHeartbeats 250000

variable {Row Colour : Type} {n m : ℕ} {colour : Row → Colour} {colourAt : Fin m → Colour}

noncomputable section

private def sourceColours (A : PrefixDiagram Row Colour n m colour colourAt) : List Colour :=
  List.ofFn (colour ∘ A.enumeration.symm) ++ List.ofFn colourAt

private def colourTag (A : PrefixDiagram Row Colour n m colour colourAt) (q : Colour) : ℕ := by
  classical
  exact (sourceColours A).idxOf q

private theorem colour_test (A : PrefixDiagram Row Colour n m colour colourAt) (a : Fin n) (j : Fin m) :
    colourTag A (colour (A.enumeration.symm a)) = colourTag A (colourAt j) ↔
      colour (A.enumeration.symm a) = colourAt j := by
  classical
  unfold colourTag
  exact List.idxOf_inj (List.mem_append_left _ (List.mem_ofFn.mpr ⟨a, rfl⟩))

private def heightHorizon (A : PrefixDiagram Row Colour n m colour colourAt) : ℕ :=
  Finset.univ.sup A.heights + 1

private def heightNumber (A : PrefixDiagram Row Colour n m colour colourAt) : ℕ :=
  Nat.ofDigits (heightHorizon A + 1) (List.ofFn A.heights)

private def originalHeightCode (A : PrefixDiagram Row Colour n m colour colourAt) : PTm 0 :=
  decodedHeights (num (heightHorizon A)) (num m) (num (heightNumber A))

private theorem original_height_at (A : PrefixDiagram Row Colour n m colour colourAt) (j : Fin m) :
    heightAtCode (originalHeightCode A) j.val = A.heights j := by
  let L : PTm 0 := num (heightHorizon A)
  let N : PTm 0 := num m
  let c : PTm 0 := num (heightNumber A)
  let i : PTm 0 := num j.val
  let B := heightHorizon A + 1
  have proof : ([] : List (Fm PTm 0)) ⊢[PRAAx] lt i N ⟶
      entry (decodedHeights L N c) i ≐ digit (heightRadix L) c i :=
    .impI (decoded_height_at L N c i Prf.hyp0)
  have read : termValue (entry (decodedHeights L N c) i) assignment =
      termValue (digit (heightRadix L) c i) assignment :=
    naturalTerms_sound proof assignment (by simp) ((holds_lt _ _ assignment).2
      (by simpa only [i, N, eval_num] using j.isLt))
  have radix : termValue (heightRadix L) assignment = B := by
    simp only [L, B, heightRadix, eval_succ, eval_num]
  have pos : 0 < termValue (heightRadix L) assignment := by rw [radix]; exact Nat.zero_lt_succ _
  change termValue (entry (decodedHeights L N c) i) assignment = A.heights j
  rw [read, eval_digit _ _ _ assignment pos, radix]
  simp only [c, i, eval_num]
  refine (ofFn_digits (b := B) A.heights ?_).2 j
  intro l
  change A.heights l < Finset.univ.sup A.heights + 1 + 1
  exact Nat.lt_succ_of_le (Nat.le_succ_of_le (Finset.le_sup (Finset.mem_univ l)))

private def originalShape (A : PrefixDiagram Row Colour n m colour colourAt) : SourceShape where
  columns := m
  horizon := heightHorizon A
  rowColours := vectorCode fun a : Fin n => num (colourTag A (colour (A.enumeration.symm a)))
  columnColours := vectorCode fun j : Fin m => num (colourTag A (colourAt j))

private theorem original_row_colour (A : PrefixDiagram Row Colour n m colour colourAt) (a : Fin n) :
    rowColour (originalShape A) a.val = colourTag A (colour (A.enumeration.symm a)) :=
  (StandardArithmetic.eval_eq assignment (vector_entry _ a)).trans (eval_num _ _)

private theorem original_column_colour (A : PrefixDiagram Row Colour n m colour colourAt) (j : Fin m) :
    columnColour (originalShape A) j.val = colourTag A (colourAt j) :=
  (StandardArithmetic.eval_eq assignment (vector_entry _ j)).trans (eval_num _ _)

/-- Compute and certify a bounded canonical height profile and matching
finite colour tests directly from the original diagram. -/
def originalCertifiedProfile (A : PrefixDiagram Row Colour n m colour colourAt) :
    CertifiedProfile A where
  shape := originalShape A
  heights := originalHeightCode A
  columns_eq := rfl
  valid :=
    ⟨decoded_heights_bounded (num (heightHorizon A)) (num m) (num (heightNumber A)),
      digitBody, data (heightRadix (num (heightHorizon A))) (num (heightNumber A)), .eqRefl _⟩
  height_eq j := original_height_at A j
  fibre_test j a := by
    erw [original_row_colour A a, original_column_colour A j]
    exact colour_test A a j

/-- The source diagram alone supplies the fixed-numeral marking search. -/
theorem prove_original_prefix_diagram_marking_search_at_numerals
    (A : PrefixDiagram Row Colour n m colour colourAt) :
    ([] : List (Fm PTm 0)) ⊢[PRAAx]
      diagramMarkingSearchResult (sourceDiagramCode A) (num m) Assignment :=
  prove_computed_prefix_diagram_marking_search_at_numerals A (originalCertifiedProfile A)

end

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalSourceDiagramComputedSearch
