import IPRADerivations.Analysis.LinearAlgebra.Fillings.GaussianFillingMarkedMap
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalReferenceGramMarking

/-! # A matrix between two bases computed by the marking search

Use the selected expansion from the reference Gram construction
and read coordinates at the actual marking returned by the search.
The source search supplies integrality. The target search gives
exact expansion of columns fixed by its projection. -/

set_option autoImplicit false
set_option maxHeartbeats 660000
set_option maxRecDepth 18000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalReferenceGram

open_ipra
open LeanProofs.IPRA.Analysis
open GaussianFillingAction (markedMap subst_markedMap markedMap_integer markedMap_exact marked_reconstruction
  flagTable flagDegree flagProjection)
open GaussianIntegerCells (integerRect)
open GaussianRationalRightMapRank (rightMap subst_rightMap)
open RationalRowSpanGaussianEmbedding (matrix subst_matrix)
open SourceCoefficientReductionSearch (searchResult)
open SpreadMatrixTrace (same)
open TerminalFillingDiagramGrid (identityMatrix subst_identityMatrix)
open TerminalFillingProductAction (fillingValid retainedFillingCount subst_retainedFillingCount)
open TerminalFillingSourceMarkingSearch (diagramMarkingSearch)
open TerminalFillingSearchProgram (diagramSearchWithComputedBounds subst_diagramSearchWithComputedBounds)

variable {n : ℕ} {Γ : List (Fm PTm n)} {A D d : PTm n}

def selectedColumns (D d : PTm n) :=
  matrix (selected D d) (retainedFillingCount D d) (count D d)

def selectedCoordinates (D d X k : PTm n) :=
  let P := fstT (diagramMarkingSearch D d)
  rightMap (identityMatrix D P d (count D d)) X (count D d) (retainedFillingCount D d) k

def selectedMap (R A D d : PTm n) :=
  let Z := sndT (diagramSearchWithComputedBounds D (fstT (diagramMarkingSearch D d)) d (count D d))
  markedMap R A d (fstT (diagramMarkingSearch A d)) (count A d) D d (count D d) Z

ipra_subst selectedColumns [subst_matrix,subst_selected,subst_retainedFillingCount,subst_count]
ipra_subst selectedCoordinates [subst_rightMap,subst_identityMatrix,diagramMarkingSearch,
  subst_count,subst_retainedFillingCount]
ipra_subst selectedMap [subst_markedMap,subst_count,subst_diagramSearchWithComputedBounds,diagramMarkingSearch]

theorem selected_reconstruction {X k : PTm n} (hd : Γ ⊢[PRAAx] fillingValid D d)
    (src : Γ ⊢[PRAAx] searchResult D d)
    (fixed : let m := retainedFillingCount D d
      Γ ⊢[PRAAx] same (rightMap (flagProjection D d) X m m k) X m k) :
    let m := retainedFillingCount D d
    Γ ⊢[PRAAx] same (rightMap (selectedColumns D d) (selectedCoordinates D d X k) m (count D d) k)
      X m k :=
  marked_reconstruction hd src.andE₂.andE₁ src.andE₂.andE₂ fixed

theorem selectedMap_integer (R A : PTm n) (src : Γ ⊢[PRAAx] searchResult D d)
    (image : let k := retainedFillingCount A d
      let s := succ (flagDegree D d)
      Γ ⊢[PRAAx] integerRect (rightMap R (flagTable D d) k (retainedFillingCount D d) s) k s) :
    Γ ⊢[PRAAx] integerRect (selectedMap R A D d) (count A d) (count D d) :=
  markedMap_integer _ _ _ _ src.andE₂.andE₂ image

theorem selectedMap_exact (R D : PTm n) (ha : Γ ⊢[PRAAx] fillingValid A d)
    (tgt : Γ ⊢[PRAAx] searchResult A d)
    (fixed : let k := retainedFillingCount A d
      let X := rightMap R (selectedColumns D d) k (retainedFillingCount D d) (count D d)
      Γ ⊢[PRAAx] same (rightMap (flagProjection A d) X k k (count D d)) X k (count D d)) :
    let k := retainedFillingCount A d
    Γ ⊢[PRAAx] same
      (rightMap (selectedColumns A d) (selectedMap R A D d) k (count A d) (count D d))
      (rightMap R (selectedColumns D d) k (retainedFillingCount D d) (count D d)) k (count D d) :=
  markedMap_exact (R := R) (D := D) (d := d) (N := count D d)
    (sndT (diagramSearchWithComputedBounds D (fstT (diagramMarkingSearch D d)) d (count D d)))
    ha tgt.andE₂.andE₁ tgt.andE₂.andE₂ fixed

#print axioms subst_selectedColumns
#print axioms subst_selectedCoordinates
#print axioms selected_reconstruction
#print axioms subst_selectedMap
#print axioms selectedMap_integer
#print axioms selectedMap_exact

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalReferenceGram
