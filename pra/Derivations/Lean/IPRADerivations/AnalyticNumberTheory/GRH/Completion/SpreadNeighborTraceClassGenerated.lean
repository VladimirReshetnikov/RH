import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadNeighborTraceClassBasis

/-! Read the actual basis used to build each stored representative.
The reference presentation concerns just one rank-one block.
The change of basis only has to be verified once, on the
underlying coefficient matrices before applying trace rows. -/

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
open SpreadNeighborObservation.Basis (matrixProgram)
open SpreadNeighborTraceFamily.Family (subst_width subst_diagonal)
open SpreadNeighborRankWeights.Program (subst_reprAt)

def pairing (A : Program) (B : Structure) :=
  matrixProgram B (functional B (degree A)) (degree A)

def model (A : Program) (Z : Family) (T : PTm 2) (B : Structure) (j t i x : PTm n) :=
  let y := pairT i x
  let z := pairT t y
  observes (actual (family T)) (weights (pairing A B)) (inst2 Z.reference j x)
    (Z.width x) (inst1 (degree A) z) (pairT j z) ⋏
    cell (traceMatrix B (degree A) z) j zero ≐ Z.diagonal j x

def charts (A : Program) (Z : Family) (T : PTm 2) (B : Structure) (t i x : PTm n) :=
  let y := pairT i x
  let z := pairT t y
  let X := SpreadNeighborBasisVolume.matrix (inst2 Z.bases (A.reprAt t y) y)
  realizes T (forms B (size A) (degree A)) X (Z.width x) (inst1 Z.size y) (inst1 (degree A) z) z

ipra_subst charts [subst_realizes,SpreadNeighborBasisVolume.subst_matrix,subst_width,subst_inst1,subst_reprAt]
ipra_subst model [subst_observes,subst_width,subst_inst1,subst_cell,subst_traceMatrix,subst_diagonal]

theorem generated_row (A : Program) (Z : Family) (T : PTm 2) (B : Structure)
    (hs : A.base.size = Z.size) (j t i x : PTm n)
    (hm : Γ ⊢[PRAAx] le one (Z.width x))
    (e : Γ ⊢[PRAAx] model A Z T B j t i x)
    (g : Γ ⊢[PRAAx] charts A Z T B t i x) :
    Γ ⊢[PRAAx] row A Z.generated B j t (pairT i x) := by
  dsimp only [row]
  refine .andI ?_ ?_
  · have u := commute _ _ _ _ _ _ _ _ _ _ hm e.andE₁ g
    unfold system traces
    have v := size_at (Γ := Γ) A t (pairT i x)
    rw [hs] at v ⊢
    ipra_rw [Z.generated_at,form_rows_at,v] using [subst_same,subst_rowMatrix]
    exact u
  · ipra_rw [snd_pair] using [subst_diagonal]
    exact e.andE₂

#print axioms generated_row

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadNeighborCoefficientCount
