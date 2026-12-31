import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalLiftColumnAddress
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalLiftReadoutSegment

/-! # Initial vectors from a short repeated class table

The initial digit selects both a class and a copy within that class.
All the selected vectors share a bound for the whole column.
The projection, precision, branching and jet programs are unchanged. -/

set_option autoImplicit false
set_option maxHeartbeats 2200000
set_option maxRecDepth 34000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalLiftPayload.Family

open_ipra
open LeanProofs.IPRA.Analysis
open RationalArgmin (rationalLE)
open RationalIndependentColumns (columnCap subst_columnCap)
open RationalMatrixAlgebra (identityMat subst_identityMat)
open TerminalLiftKernel.Program (width)
open TerminalLiftResidual (norm)
open TerminalTraceGram (Data)

variable {n : ℕ} {Γ : List (Fm PTm n)} (s : Family) (Y r L g f : PTm 2)

def classSource : Family :=
  {s with
    program := s.program.fromReadout (labelReader Y) (columnReader r)
      (labelReader L) (labelReader g) (labelReader f)}

theorem class_source_bound (d : Data n) (A T t a W J D y i j h U v l : PTm n)
    {b c k q R : PTm n}
    (dim : Γ ⊢[PRAAx] s.program.width (observationInput t a W J D y i j h U (info d A T v)) zero ≐ b)
    (short : Γ ⊢[PRAAx] columnCap (identityMat (inst2 L l v*c*b)) (inst2 Y l v)
      (inst2 L l v*c*b) k q)
    (hj : Γ ⊢[PRAAx] lt (inst2 r j v) k) (hl : Γ ⊢[PRAAx] lt (inst2 g l v) c)
    (hf : Γ ⊢[PRAAx] lt (inst2 f l v) (inst2 L l v))
    (cap : Γ ⊢[PRAAx] rationalLE q R) :
    let x := observationInput t a W J D y i j h U (info d A T v)
    let P := (s.classSource Y r L g f).program
    Γ ⊢[PRAAx] rationalLE (norm (inst2 P.source l x) (P.width x zero) zero) R := by
  intro x P
  have read := label_read (Γ := Γ) d A T t a W J D y i j h U v l
  refine s.program.readout_bound (labelReader Y) (columnReader r)
    (labelReader L) (labelReader g) (labelReader f)
    l x (c := c) (k := k) ?_ ?_ ?_ ?_ cap
  · dsimp only [x,width]
    unfold width at dim
    ipra_rw [read L,read Y,dim] using [subst_columnCap,subst_identityMat,subst_inst2]
    exact short
  · exact lt_congr (column_read d A T t a W J D y i j h U v l r).eqSymm (.eqRefl _) hj
  · exact lt_congr (read g).eqSymm (.eqRefl _) hl
  · exact lt_congr (read f).eqSymm (read L).eqSymm hf

#print axioms class_source_bound

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalLiftPayload.Family
