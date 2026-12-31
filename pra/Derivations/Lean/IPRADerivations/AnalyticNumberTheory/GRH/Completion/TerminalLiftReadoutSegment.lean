import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalLiftStartColumn
import IPRADerivations.Foundations.StackedRowBlockIndexing

/-! # Taking a source block from the repeated class list

A class g occupies L consecutive blocks. Each copy contains the
initial number of coordinates of the jet program. Any copy picked
by the observation inherits the squared norm bound of the column. -/

set_option autoImplicit false
set_option maxHeartbeats 1300000
set_option maxRecDepth 17000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalLiftKernel.Program

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.StackedRowBlockIndexing (block_row_index_lt)
open RationalArgmin (rationalLE)
open RationalIndependentColumns (columnCap)
open RationalMatrixAlgebra (identityMat)
open TerminalLiftResidual (norm)

variable {n : ℕ} {Γ : List (Fm PTm n)} (s : Program) (Y j L g v : PTm 2)

def blockOffset (s : Program) (L g v : PTm 2) :=
  (L*g+v)*s.width (var 1) zero

def fromReadout := s.fromColumn Y j (s.blockOffset L g v)

theorem block_offset (l x : PTm n) :
    Γ ⊢[PRAAx] inst2 (s.blockOffset L g v) l x ≐
      (inst2 L l x*inst2 g l x+inst2 v l x)*s.width x zero := by
  ipra_eval [blockOffset,width,subst_inst2]

theorem readout_bound (l x : PTm n) {c k q R : PTm n}
    (short : Γ ⊢[PRAAx] columnCap (identityMat (inst2 L l x*c*s.width x zero)) (inst2 Y l x)
      (inst2 L l x*c*s.width x zero) k q)
    (hj : Γ ⊢[PRAAx] lt (inst2 j l x) k)
    (hl : Γ ⊢[PRAAx] lt (inst2 g l x) c) (hv : Γ ⊢[PRAAx] lt (inst2 v l x) (inst2 L l x))
    (cap : Γ ⊢[PRAAx] rationalLE q R) :
    let P := s.fromReadout Y j L g v
    Γ ⊢[PRAAx] rationalLE (norm (inst2 P.source l x) (P.width x zero) zero) R := by
  refine s.source_norm Y j (s.blockOffset L g v) l x short hj ?_ cap
  have row := block_row_index_lt _ _ _ _ hl hv
  ipra_rw [s.block_offset L g v l x]
  exact le_congr (by ipra_ring) (.eqRefl _) (mul_le_mul_right (s.width x zero) row)

#print axioms block_offset
#print axioms readout_bound

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalLiftKernel.Program
