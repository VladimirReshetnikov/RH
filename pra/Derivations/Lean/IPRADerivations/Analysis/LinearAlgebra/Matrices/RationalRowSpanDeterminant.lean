import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalCharacterMoments
import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalTraceColumnComparison

/-! # Restricted determinants from trace differences in a row span

Compare the two trace columns for each power through the first
restricted dimension. At power zero their pairing determines the
dimensions. At the remaining powers it determines the determinants. -/

set_option autoImplicit false
set_option maxHeartbeats 1300000
set_option maxRecDepth 24000

namespace LeanProofs.IPRA.Analysis.RationalMatrixAverages

open_ipra
open RationalArgmin (rationalEq rationalEq_congr subst_rationalEq)
open RationalBlockTriangular (zeroMat subst_zeroMat)
open RationalCyclicAction (power subst_power restricted subst_restricted projectedTrace
  subst_projectedTrace sameProjectedTraces equal_dimensions determinant_of_projected_traces)
open RationalMatrixAlgebra
open RationalMatrixTraceAndProjectors (matTrace_congr_matEq)
open RationalProjectedEnergy (isRow subst_isRow)
open RationalScalarDeterminantGaussianEmbedding (determinant subst_determinant)
open RationalSymmetricFactorization (symmetric subst_symmetric)

variable {n : ℕ} {Γ : List (Fm PTm n)} {U V c : PTm 2}
  {N M i w x y m r P Q k S A B a b : PTm n}

/-- Each power may use its own linear combination of rows.
The two ambient dimensions m and r may differ. -/
def traceDifferenceRows (U V : PTm 2) (N A B m r x y S k a : PTm n) :=
  let col := fun (W : PTm 2) (T h v : PTm n) =>
    traceColumn W (Syn.shift N) (power (Syn.shift T) (Syn.shift h) (var 0)) (Syn.shift h) (Syn.shift v)
  Fm.all (le (var 0) (Syn.shift a) ⟶ sameModuloRows (Syn.shift S) (col U A m x) (col V B r y)
    (Syn.shift k) (Syn.shift N) one)

ipra_subst traceDifferenceRows [Syn.shift_subst,Syn.subst_shift,subst_sameModuloRows,subst_traceColumn,
  subst_power,subst_inst2]

theorem traceDifferenceRows_at {j : PTm n}
    (diff : Γ ⊢[PRAAx] traceDifferenceRows U V N A B m r x y S k a)
    (hj : Γ ⊢[PRAAx] le j a) :
    Γ ⊢[PRAAx] sameModuloRows S (traceColumn U N (power A m j) m x)
      (traceColumn V N (power B r j) r y) k N one := by
  ipra_elim diff at j with [hj] using [traceDifferenceRows,subst_sameModuloRows,subst_traceColumn,
    subst_power,subst_inst2]

theorem projected_of_rows
    (hi : Γ ⊢[PRAAx] lt i N) (row : Γ ⊢[PRAAx] isRow c M N i w)
    (h : Γ ⊢[PRAAx] matEq P (weighted c U N w x m) m m)
    (h' : Γ ⊢[PRAAx] matEq Q (weighted c V N w y r) r r)
    (sym : Γ ⊢[PRAAx] symmetric M N)
    (kill : Γ ⊢[PRAAx] matEq (matMul S M k N N) (zeroMat k N) k N)
    (diff : Γ ⊢[PRAAx] traceDifferenceRows U V N A B m r x y S k a) :
    Γ ⊢[PRAAx] sameProjectedTraces A P m B Q r a := by
  unfold sameProjectedTraces
  ipra_enter [hj] with [hi,row,h,h',sym,kill,diff] using [subst_isRow,subst_matEq,subst_weighted,
    subst_matMul,subst_symmetric,subst_zeroMat,subst_traceDifferenceRows,subst_rationalEq,subst_projectedTrace]
  exact compare_trace_columns hi row h h' sym kill (traceDifferenceRows_at diff hj)

theorem determinant_of_rows {J L T J' L' T' : PTm n}
    (hi : Γ ⊢[PRAAx] lt i N) (row : Γ ⊢[PRAAx] isRow c M N i w)
    (h : Γ ⊢[PRAAx] matEq P (weighted c U N w x m) m m)
    (h' : Γ ⊢[PRAAx] matEq Q (weighted c V N w y r) r r)
    (sym : Γ ⊢[PRAAx] symmetric M N)
    (kill : Γ ⊢[PRAAx] matEq (matMul S M k N N) (zeroMat k N) k N)
    (diff : Γ ⊢[PRAAx] traceDifferenceRows U V N A B m r x y S k a)
    (left : Γ ⊢[PRAAx] restricted A P J L T m a)
    (right : Γ ⊢[PRAAx] restricted B Q J' L' T' r b) :
    Γ ⊢[PRAAx] a ≐ b ⋏ rationalEq (determinant T a) (determinant T' b) := by
  have e := compare_trace_columns hi row h h' sym kill (traceDifferenceRows_at diff (zero_le a))
  have dim := equal_dimensions left right (rationalEq_congr
    (matTrace_congr_matEq (moment_zero A P m)) (matTrace_congr_matEq (moment_zero B Q r)) e)
  refine .andI dim ?_
  ipra_rw [dim.eqSymm] at right using [subst_restricted]
  ipra_rw [dim.eqSymm] using [subst_rationalEq,subst_determinant]
  exact determinant_of_projected_traces left right (projected_of_rows hi row h h' sym kill diff)

#print axioms traceDifferenceRows_at
#print axioms projected_of_rows
#print axioms determinant_of_rows

end LeanProofs.IPRA.Analysis.RationalMatrixAverages
