import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadNeighborTraceObservedAtlas

/-! Construct the observation matrix directly. Its cell
equations are automatic, so only a Gram frame and a numerator
bound remain in the finite list coverage test. -/

set_option autoImplicit false
set_option maxHeartbeats 250000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadNeighborObservation

open_ipra
open LeanProofs.IPRA.Analysis

open GaussianRationalHorner (qmul subst_qmul)
open GaussianRationalPowerAlgebra (qmul_commutative commute_nested)
open GaussianReciprocalHorner (qmul_associative)
open GaussianRationalSyntheticDivision (qmul_congr)
open GaussianRationalFiniteSum (sum subst_sum termsEqual multiply_body_at sum_multiply)
open GaussianRationalFubini (row column row_entry column_entry row_sum_at column_sum_at)
open GaussianPolynomialDeterminantTerms (cell subst_cell)
open GaussianRationalMatrixFiniteSums (scalarBody scalarData subst_scalarData scalar_body_at)
open GaussianRationalRightMapRank (rightMap subst_rightMap right_map_cell)
open SpreadNeighborSquareShell (trace subst_trace value subst_value)
variable {n : ℕ} {Γ : List (Fm PTm n)}

open SpreadNeighborPartMatrix (table subst_table at_cell)
open SpreadNeighborGramFrame (frame)
open GaussianPositiveRealArithmetic (numerator)
open SpreadNeighborShellProgram (Parameters parameters marks vectors)
open SpreadNeighborShellList (position)
open SpreadNeighborColumn (canonical)
open SpreadNeighborSquareShell (shell)

def rowCode (T W : PTm 2) : PTm 2 :=
  let y := sndT (var 1)
  combination (actual T) W (fstT y) (sndT y) (fstT (var 1)) (var 0)

def matrix (T W : PTm 2) (d f z : PTm n) := table (rowCode T W) d (pairT f z)
ipra_subst matrix [subst_table]

theorem rowCode_at (T W : PTm 2) (i j f z : PTm n) :
    Γ ⊢[PRAAx] inst2 (rowCode T W) j (pairT i (pairT f z)) ≐
      combination (actual T) W f z i j := by
  ipra_eval [rowCode,subst_combination]

theorem compiled (T W : PTm 2) (d f z : PTm n) :
    Γ ⊢[PRAAx] observes (actual T) W (matrix T W d f z) d f z := by
  ipra_enter [hi,hj] using [subst_matrix,subst_combination,subst_cell]
  exact (at_cell (rowCode T W) _ hi hj).eqTrans (rowCode_at _ _ _ _ _ _)

theorem installed {P : Parameters} {T W : PTm 2} {dim : PTm 1}
    {H U M N C t x X L : PTm n} (b : Γ ⊢[PRAAx] parameters P dim M N C x)
    (hn : Γ ⊢[PRAAx] lt zero N)
    (a : Γ ⊢[PRAAx] frame (matrix T W N M (pairT t x)) H U L N C)
    (p : Γ ⊢[PRAAx] le (numerator (fstT (sum (expected P.targets W) M (pairT t x)))) C)
    (h : Γ ⊢[PRAAx] shell T P.targets M N X (pairT t x)) :
    let r := position T P.targets M N X (pairT t x)
    Γ ⊢[PRAAx] lt r (inst2 (marks P T dim) t x) ⋏
      inst2 (vectors P T dim) r (pairT t x) ≐ canonical X N :=
  covered b hn a (compiled T W _ _ _) p h

#print axioms installed

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadNeighborObservation
