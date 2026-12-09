import IPRADerivations.AnalyticNumberTheory.GRH.Completion.ContourCountRoots
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SideMarksLines

/-!
# The selected sides avoid every root of the list

`ContourCountRoots.offSides J S L U R` says that every entry of the list `R` is outside the closed
rectangle `[L/S, 2] × [−U/S, U/S]` (crossing bit zero) or strictly inside it. This module derives it
for the sides selected by the bounded searches of `SideMarksLines`:

* `off_sides_of_mark`: `offSides J S (leftSide J S L R) (heightSide S U R) R`, for arbitrary terms
  `J`, `S`, `L`, `U`, `R` in an arbitrary context.

The selected sides satisfy `L ≤ leftSide J S L R ≤ L + length R` and
`U ≤ heightSide S U R ≤ U + length R` (`SideMarksLines.left_side_range`, `height_side_range`).

Hypothesis of `off_sides_of_mark` (an explicit argument; it is not proved here):

* `offRight J R`: no entry of `R` has real part exactly `2`, that is,
  `realPositive J R_i ≠ 2 · rawDen R_i + realNegative R_i` for every `i < length R`.

The hypothesis cannot be removed by a choice of the left abscissa and of the half-height: the right
side of the rectangle is fixed at `2`, and an entry with real part `2` and imaginary part `0` is on
the right side of every rectangle of the family.
-/

set_option autoImplicit false

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.SideMarksOffSides

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.MasterCertificate (entry)
open LeanProofs.IPRA.Foundations.SequenceComposition (length)
open GaussianRationalL1 (rawDen)
open RetainedInteriorRootSquare (realPositive realNegative)
open ContourCountRoots (offSides)
open SideMarksLines (leftSide heightSide subst_leftSide subst_heightSide marked_entry_off_sides)
open scoped Fm

variable {n : ℕ} {Γ : List (Fm PTm n)}

/-- No entry of `R` has real part exactly `2`. -/
def offRight (J R : PTm n) : Fm PTm n :=
  .all (lt (var 0) (length (Syn.shift R)) ⟶
    neg (realPositive (Syn.shift J) (entry (Syn.shift R) (var 0)) ≐
      two*rawDen (entry (Syn.shift R) (var 0))+realNegative (entry (Syn.shift R) (var 0))))

/-- No entry of the list lies on a side of the rectangle with the selected left abscissa and
half-height, if no entry has real part exactly `2`. -/
theorem off_sides_of_mark (J S L U R : PTm n) (right : Γ ⊢[PRAAx] offRight J R) :
    Γ ⊢[PRAAx] offSides J S (leftSide J S L R) (heightSide S U R) R := by
  have eL : Syn.shift (leftSide J S L R) =
      leftSide (Syn.shift J) (Syn.shift S) (Syn.shift L) (Syn.shift R) := by
    simp only [Syn.shift, subst_leftSide]
  have eU : Syn.shift (heightSide S U R) = heightSide (Syn.shift S) (Syn.shift U) (Syn.shift R) := by
    simp only [Syn.shift, subst_heightSide]
  unfold offSides
  rw [eL, eU]
  refine .allI (.impI ?_)
  exact marked_entry_off_sides (Syn.shift J) (Syn.shift S) (Syn.shift L) (Syn.shift U) (Syn.shift R)
    (var 0) Prf.hyp0 (.impI (right.allOpen.wk.impE Prf.hyp0).wk)

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.SideMarksOffSides
