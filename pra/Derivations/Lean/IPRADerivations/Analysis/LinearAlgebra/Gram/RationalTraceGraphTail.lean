import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalTraceGraphLift

/-! # Return the tail of a graph lift to the original lattice

Only the witness for the last columns changes. The cut, test entries,
projected columns and their costs are untouched. -/

set_option autoImplicit false
set_option maxHeartbeats 650000
set_option maxRecDepth 16000

namespace LeanProofs.IPRA.Analysis.PairedDiscriminants.Side

open_ipra
open RationalBlockPartitions (lower)
open RationalGraphKernel (system pad read_graph pad_mul)
open RationalIntegralBlocks (integer_mul integer_hcat integer_zero integer_identity)
open RationalMatrixAlgebra

variable {n : ℕ} {Γ : List (Fm PTm n)} {s : Side n}
variable {P H U V J O b j t e τ T M N f Q L D a m d : PTm n}

def dropGraph (s : Side n) (m d : PTm n) :=
  {s with lift := matMul (lower m d) s.lift d (m+d) s.tail}

theorem drop_graph (ok : Γ ⊢[PRAAx] s.lifted P H U V J O b j t e τ T M N f
    (system Q L a m d) (pad D b m d) (m+a) (m+d)) :
    Γ ⊢[PRAAx] (s.dropGraph m d).lifted P H U V J O b j t e τ T M N f Q D a d := by
  have valid := ok.andE₁
  ipra_rcases ok.andE₂ as ⟨integral,ker,eq⟩
  have iv := integer_mul (integer_hcat (integer_zero d m) (integer_identity d)) integral
  exact .andI valid (.andI iv (.andI (read_graph ker).andE₂
    (matEq_trans (matEq_symm (pad_mul D s.lift b m d s.tail)) eq)))

#print axioms drop_graph

end LeanProofs.IPRA.Analysis.PairedDiscriminants.Side
