import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadIndexPoolSource
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadIndexSourceBasis
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalLiftAllColumns

/-! # The initial vector of a selected orbit column

Use the recorded source index in every observation. Thus its bound
uses only membership in the measured list and the size of the source
parameters, with no separate short vector to find for each lift. -/

set_option autoImplicit false
set_option maxHeartbeats 3900000
set_option maxRecDepth 56000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadRamifiedIndex.OrbitWitness

open_ipra
open LeanProofs.IPRA.Analysis
open GaussianRationalSyntheticBounds (natCode)
open NearRowsCofinal (cutoffCoordinate)
open PrimeRemainderPairedSourceConfiguration (Inputs)
open RationalArgmin (rationalLE)
open RationalCyclicAction (bound)
open SourceCoefficientReductionCellDiagram (cellDiagram)
open SpreadColumnBasis (sourceBound)
open TerminalFillingProductAction (retainedFillingCount)
open TerminalGainCofinalSource (placeCount_positive)
open TerminalLiftPayload (Family)
open TerminalLiftPayload.Family (observationInput info)
open TerminalLiftResidual (norm)
open TerminalSourceFamilyTable (columns)
open TerminalTraceGram (Data)

variable {Γ : List (Fm PTm 1)} (w : OrbitWitness) (S : Inputs) (t D : PTm 1)
  (s : Family) (g u : PTm 2)

def sourceFamily : Family :=
  let a := w.src
  s.fromDifferences (w.sourceSelector S t D) g u a.shape a.rows a.cell a.size
    (w.sourcePlaces S t D) (interior S cutoffCoordinate t D) a.classes w.maps.width

def sourceWidth :=
  let a := w.src
  retainedFillingCount (cellDiagram a.shape a.rows a.cell) (columns a.shape)

def repeats := pw (succ (interior S cutoffCoordinate t D)) (w.sourcePlaces S t D)

theorem selected_start (d : Data 1) (A T τ a W J E y i j h U l R : PTm 1)
    (hq : Γ ⊢[PRAAx] le one S.leftModulus) (basic : Γ ⊢[PRAAx] w.basicData)
    (shape : Γ ⊢[PRAAx] w.sourceShape S t D)
    (dim : Γ ⊢[PRAAx] s.program.width
      (observationInput τ a W J E y i j h U (info d A T (var 0))) zero ≐ w.sourceWidth)
    (hj : Γ ⊢[PRAAx] lt j (w.selectedRank S t D))
    (hg : Γ ⊢[PRAAx] lt (inst2 g l (var 0)) w.src.classes)
    (hu : Γ ⊢[PRAAx] lt (inst2 u l (var 0)) (w.repeats S t D))
    (cap : let f := w.sourcePlaces S t D
      Γ ⊢[PRAAx] rationalLE (bound (natCode (sourceBound w.src.size f w.src.height w.src.box)) f) R) :
    let x := observationInput τ a W J E y i j h U (info d A T (var 0))
    let P := (w.sourceFamily S t D s g u).program
    Γ ⊢[PRAAx] rationalLE (norm (inst2 P.source l x) (P.width x zero) zero) R := by
  have hf := placeCount_positive S cutoffCoordinate t w.M zero hq
  have src := w.conditions_of_shape S t D hf shape
  have slot := (w.selected_column S t D j basic hj).andE₂.andE₁
  exact s.differences_bound (w.sourceSelector S t D) g u w.src.shape w.src.rows w.src.cell
    w.src.size (w.sourcePlaces S t D) (interior S cutoffCoordinate t D) w.src.classes
    w.maps.width d A T τ a W J E y i j h U l src dim slot hg hu cap

#print axioms selected_start

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadRamifiedIndex.OrbitWitness
