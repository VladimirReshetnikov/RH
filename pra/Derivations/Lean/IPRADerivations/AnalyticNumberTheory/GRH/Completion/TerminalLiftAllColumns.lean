import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadBasisAllColumns
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalLiftClassSource

/-! # Starting a lift before pivot selection

Use the whole readout of scalar differences as one fixed table.
The output index chooses a source column. The first tuple digit
chooses the class and the position in the list of scalar residues. -/

set_option autoImplicit false
set_option maxHeartbeats 2000000
set_option maxRecDepth 29000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalLiftPayload.Family

open_ipra
open LeanProofs.IPRA.Analysis
open GaussianRationalSyntheticBounds (natCode)
open RationalArgmin (rationalLE)
open RationalCyclicAction (bound)
open SourceCoefficientReductionCellDiagram (cellDiagram)
open SpreadColumnBasis (allColumns all_columns sourceConditions sourceBound)
open TerminalFillingProductAction (retainedFillingCount)
open TerminalLiftResidual (norm)
open TerminalSourceFamilyTable (columns)
open TerminalTraceGram (Data)

variable {Γ : List (Fm PTm 1)} (s : Family) (r g u : PTm 2)
  (S q c k f z B w : PTm 1)

def fromDifferences : Family :=
  s.classSource (Syn.shift (allColumns S q c k f z B w)) r (Syn.shift (pw (succ z) f)) g u

theorem differences_bound (d : Data 1) (A T t a W J D y i j h U l : PTm 1) {H b R : PTm 1}
    (src : Γ ⊢[PRAAx] sourceConditions S q c k f H b z B w)
    (dim : Γ ⊢[PRAAx] s.program.width
      (observationInput t a W J D y i j h U (info d A T (var 0))) zero ≐
        retainedFillingCount (cellDiagram S q c) (columns S))
    (hj : Γ ⊢[PRAAx] lt (inst2 r j (var 0)) w) (hg : Γ ⊢[PRAAx] lt (inst2 g l (var 0)) B)
    (hu : Γ ⊢[PRAAx] lt (inst2 u l (var 0)) (pw (succ z) f))
    (cap : Γ ⊢[PRAAx] rationalLE (bound (natCode (sourceBound k f H b)) f) R) :
    let x := observationInput t a W J D y i j h U (info d A T (var 0))
    let P := (s.fromDifferences r g u S q c k f z B w).program
    Γ ⊢[PRAAx] rationalLE (norm (inst2 P.source l x) (P.width x zero) zero) R := by
  have fixed (v : PTm 1) : inst2 (Syn.shift v) l (var 0) = v := subst_shift_unary v l
  refine s.class_source_bound (Syn.shift (allColumns S q c k f z B w)) r
    (Syn.shift (pw (succ z) f)) g u d A T t a W J D y i j h U (var 0) l dim ?_ hj hg ?_ cap
  · rw [fixed,fixed]
    exact (all_columns src).andE₂
  · rw [fixed]
    exact hu

#print axioms differences_bound

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalLiftPayload.Family
