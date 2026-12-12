import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadNeighborTraceBasisSample
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadNeighborBoxTrace
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadNeighborDistinctSamples

/-! Every centered box count of coefficient solutions is
a lower bound for the number of trace marks. The bounded
search decoder comes from separation of distinct words. -/

set_option autoImplicit false
set_option maxHeartbeats 250000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadNeighborObservation.Basis

open_ipra
open LeanProofs.IPRA.Analysis

open LeanProofs.IPRA.Foundations.GuardedTotalization (sel sel_zero sel_one)
open SourceCoefficientReductionSignedScalar (signed signed_zero signed_congr_parts subst_signed)
open GaussianRationalHorner (qmul qzero subst_qmul subst_qzero)
open GaussianRationalSyntheticDivision (qmul_congr qmul_zero_right)
open GaussianRationalFiniteSum (sum subst_sum)
open GaussianPolynomialDeterminantTerms (cell subst_cell)
open SpreadNeighborSeries.Family.Regular (Structure forms count subst_count)
open SpreadNeighborAdjugate (factor subst_factor)
open SpreadNeighborPartMatrix (table subst_table)
open SpreadNeighborSquareShell (trace subst_trace)
open SpreadNeighborSeries.Family.Regular (constant subst_constant)
variable {n : ℕ} {Γ : List (Fm PTm n)}

open GaussianScalarDeterminant (scalarDet)
open SpreadOrthogonalProjector (gram subst_gram)
open SpreadMatrixTrace (same)
open SpreadNeighborGramFrame (frame subst_frame)
open SpreadNeighborMetricProgram (partners)
open SpreadNeighborSeries.Family.Regular (targets fits)
open GaussianPositiveRealArithmetic (numerator)
open SpreadNeighborGramPrice (cost paid)
open SpreadNeighborSquareShell (shell)
open SpreadNeighborShellProgram (Parameters parameters marks vectors)
open SpreadNeighborColumn (canonical)
open SpreadNeighborShellList (position)

open SpreadNeighborBox (valid sound subst_vector listed)
open SpreadNeighborSquareShell (subst_shell)
open SpreadNeighborShellSampling (subst_tests)

def check (A : Structure) (D F P radius : PTm 1) : PTm 2 :=
  let z := var 1
  SpreadNeighborBox.cost (forms A D F) (targets P) (inst1 F z) (inst1 D z) (inst1 radius z) (var 0) z

theorem check_at (A : Structure) (D F P radius : PTm 1) (i z : PTm n) :
    inst2 (check A D F P radius) i z = SpreadNeighborBox.cost (forms A D F) (targets P)
      (inst1 F z) (inst1 D z) (inst1 radius z) i z := by
  ipra_eval [check,SpreadNeighborBox.subst_cost,subst_inst1]

theorem all_words (A : Structure) (D F P radius : PTm 1) (z : PTm n) :
    Γ ⊢[PRAAx] valid (forms A D F) (targets P) (check A D F P radius)
      (inst1 F z) (inst1 D z) (inst1 radius z) z := by
  ipra_enter [_hi,e] using [subst_shell,subst_vector,subst_inst1]
  rw [check_at] at e ⊢
  exact sound e

variable {F D P dim : PTm 1} {Q : Parameters} {x t H b C : PTm n}

theorem box_count (A : Structure) (radius : PTm 1)
    (a : Γ ⊢[PRAAx] parameters Q dim (inst1 F (pairT t x)) (inst1 D (pairT t x)) C x)
    (h : Γ ⊢[PRAAx] ready A D F P H b C (pairT t x)) :
    let B := atlas A (functional A F) Q F P
    let S := traces A (functional A F) D F
    Γ ⊢[PRAAx] le (inst2 (SpreadNeighborBox.count (check A D F P radius) radius dim) t x)
      (inst2 (marks B S dim) t x) := by
  have v := all_words (Γ := Γ) A D F P radius (pairT t x)
  ipra_rw [a.andE₂.andE₁.eqSymm] at v using [SpreadNeighborBox.subst_valid]
  have u := SpreadNeighborShellSampling.decoded (listed v)
  ipra_rw [a.andE₂.andE₁] at u using [subst_tests]
  exact sampled A _ _ _ a h u

#print axioms box_count

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadNeighborObservation.Basis
