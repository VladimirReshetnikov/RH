import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalAverageComparison

/-! # Pairwise comparisons imply a bound for the trace of the squared average -/

set_option autoImplicit false
set_option maxHeartbeats 1600000
set_option maxRecDepth 6800

namespace LeanProofs.IPRA.Analysis.RationalMatrixAverages

open_ipra
open GaussianRationalSyntheticBounds (natCode add_monotone)
open RationalArgmin (rationalLE subst_rationalLE rationalLE_congr reflexive)
open RationalArithmetic (add multiply multiply_monotone)
open RationalDivision (reciprocal)
open RationalMatrixAlgebra
open RationalMatrixTraceAndProjectors (matTrace subst_matTrace matTrace_congr_matEq matTrace_add
  matTrace_scale matTrace_mul_cyclic)
open RationalGreedySubspaceSelection (matAvg matSum matSum_zero matSum_succ subst_matSum subst_matAvg)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def pairLe (F B : PTm 2) (N x y m : PTm n) :=
  Fm.all (lt (var 0) (Syn.shift N) ⟶
    testLe F B (inst2 F (var 0) (Syn.shift x)) (inst2 B (var 0) (Syn.shift y))
      (Syn.shift N) (Syn.shift x) (Syn.shift y) (Syn.shift m))

ipra_subst pairLe [Syn.shift_subst,Syn.subst_shift]

theorem row_le {F B : PTm 2} {N x y m i : PTm n} (h : Γ ⊢[PRAAx] pairLe F B N x y m)
    (hi : Γ ⊢[PRAAx] lt i N) :
    Γ ⊢[PRAAx] testLe F B (inst2 F i x) (inst2 B i y) N x y m := by
  ipra_elim h at i with [hi] using [pairLe,subst_testLe,subst_inst2]

theorem test_swap {D E A B m : PTm n}
    (h : Γ ⊢[PRAAx] rationalLE (test D A m) (test E B m)) :
    Γ ⊢[PRAAx] rationalLE (test A D m) (test B E m) :=
  rationalLE_congr (matTrace_mul_cyclic D A m m) (matTrace_mul_cyclic E B m m) h

theorem average_square_le {F B : PTm 2} {N x y m : PTm n}
    (hN : Γ ⊢[PRAAx] le one N) (h : Γ ⊢[PRAAx] pairLe F B N x y m) :
    let A := matAvg F N x m
    let C := matAvg B N y m
    Γ ⊢[PRAAx] rationalLE (matTrace (matMul A A m m m) m) (matTrace (matMul C C m m m) m) := by
  intro A C
  refine average_le (F := F) (B := B) (x := x) (y := y) (D := A) (E := C) (m := m) hN ?_
  unfold testLe A C
  ipra_enter [hi] with [hN,h] using [subst_pairLe,subst_rationalLE,subst_test,subst_inst2,subst_matAvg]
  exact test_swap (average_le hN (row_le h hi))

#print axioms average_square_le

end LeanProofs.IPRA.Analysis.RationalMatrixAverages
