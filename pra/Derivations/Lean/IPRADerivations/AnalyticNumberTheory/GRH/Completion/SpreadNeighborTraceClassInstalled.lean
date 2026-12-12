import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadNeighborTraceClassGeometric

/-! Construct the equations of each lattice from its own basis.
The coefficient tuple T belongs to a single reference block.
The chart repeats that block and pulls it back by the recorded
representative. No condition on the first coordinates of the
resulting integral basis enters the construction. -/

set_option autoImplicit false
set_option maxHeartbeats 155000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadNeighborCoefficientCount

open_ipra
open LeanProofs.IPRA.Analysis

open GaussianRationalHorner (qmul subst_qmul)
open GaussianRationalSyntheticDivision (qmul_congr)
open GaussianPolynomialDeterminantTerms (cell subst_cell)
open SourceCoefficientReductionSignedScalar (signed signed_congr_parts subst_signed)
open SpreadNeighborSeries.Family.Regular (Structure forms targets)
open SpreadNeighborSquareShell (trace subst_trace value subst_value shell subst_shell)
open SpreadNeighborTraceFamily (Family)
open SpreadNeighborRankWeights (Program)
open SpreadMatrixTrace (same subst_same)
open SpreadNeighborObservation
open SpreadNeighborObservation.Basis (traces functional traceMatrix subst_traceMatrix traceTargets)
variable {n : ℕ} {Γ : List (Fm PTm n)}

open SpreadNeighborTraceForm (pull subst_pull)
open SpreadNeighborRepeatedTrace (tiles subst_tiles)
open SpreadNeighborTraceFamily.Family (subst_width)
open SpreadNeighborRankWeights.Program (subst_reprAt)

def change (A : Program) (Z : Family) (t y : PTm n) :=
  SpreadNeighborBasisVolume.matrix (inst2 Z.bases (A.reprAt t y) y)

def transformed (A : Program) (Z : Family) (T : PTm 2) (j t y : PTm n) :=
  let d := inst1 Z.size y
  pull (tiles (trace T j (pairT t y)) (Z.width (sndT y)) d) (change A Z t y) d

def installed (A : Program) (Z : Family) (T : PTm 2) : PTm 2 :=
  let z := sndT (var 1)
  transformed A Z T (var 0) (fstT z) (sndT z)

ipra_subst change [SpreadNeighborBasisVolume.subst_matrix,subst_reprAt]
ipra_subst transformed [subst_change,subst_trace,subst_tiles,subst_width,subst_pull,subst_inst1]

theorem installed_at (A : Program) (Z : Family) (T : PTm 2) (j t y : PTm n) :
    Γ ⊢[PRAAx] trace (installed A Z T) j (pairT t y) ≐ transformed A Z T j t y := by
  unfold trace
  ipra_eval [installed,subst_transformed]

theorem installed_chart (A : Program) (Z : Family) (T : PTm 2) (t y f : PTm n) :
    Γ ⊢[PRAAx] realizes T (installed A Z T) (change A Z t y)
      (Z.width (sndT y)) (inst1 Z.size y) f (pairT t y) := by
  ipra_enter [_hj] using [subst_change,subst_width,subst_pull,subst_trace,subst_tiles,subst_inst1,subst_same]
  ipra_rw [installed_at] using [subst_same]
  unfold transformed
  ipra_enter [_hi,_hk] using [subst_cell,subst_change,subst_pull,subst_tiles,subst_trace,subst_width,subst_inst1]
  exact .eqRefl _

theorem installed_observation (A : Program) (Z : Family) (T : PTm 2) (W : PTm 1)
    (t y f j O : PTm n)
    (hm : Γ ⊢[PRAAx] le one (Z.width (sndT y)))
    (e : Γ ⊢[PRAAx] observes (actual (family T)) (weights W) O (Z.width (sndT y)) f (pairT j (pairT t y))) :
    let d := inst1 Z.size y
    Γ ⊢[PRAAx] same (pull (tiles O (Z.width (sndT y)) d) (change A Z t y) d)
      (rowMatrix (installed A Z T) W j d f (pairT t y)) d d :=
  commute _ _ _ _ _ _ _ _ _ _ hm e (installed_chart A Z T t y f)

#print axioms installed_observation

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadNeighborCoefficientCount
