import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadNeighborTraceClassAlignment

/-! Send every solution of the integral coefficient equations
to the stored trace equations on the same word. The external
squared-prime factor cancels on rows before the filter runs. -/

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

open SpreadNeighborObservation.Basis (matrixProgram)
open SpreadNeighborBox (cost sound complete subst_cost)
open SpreadNeighborSquareShell (component)

def test (A : Program) (Z : Family) (B : Structure) (radius : PTm 1) :=
  Basis.check B (size A) (degree A) (prime Z) radius

def count (A : Program) (Z : Family) (B : Structure) (radius : PTm 1) :=
  SpreadNeighborBox.count (test A Z B radius) radius A.base.size

theorem ordinary (A : Program) (Z : Family) (B : Structure) (t y X : PTm n)
    (hd : Γ ⊢[PRAAx] lt zero (inst1 A.base.size y))
    (h : Γ ⊢[PRAAx] aligned A Z B t y)
    (s : Γ ⊢[PRAAx] shell (forms B (size A) (degree A)) (targets (prime Z))
      (inst1 (degree A) (pairT t y)) (inst1 (size A) (pairT t y)) X (pairT t y)) :
    Γ ⊢[PRAAx] shell (A.ordinaryForms Z) Z.normTargets
      (inst1 A.params.forms y) (inst1 A.base.size y) X (pairT t y) := by
  have hn := lt_congr (.eqRefl _) (size_at A t y).eqSymm hd
  have v := to_trace (matrixProgram B (functional B (degree A)) (degree A)) hn s
  ipra_rw [size_at A t y,degree_at A t y] at v using [subst_shell]
  exact transfer A Z B _ _ _ hd h v

theorem stored_hit (A : Program) (Z : Family) (B : Structure) (radius : PTm 1)
    (hf : A.base.forms = Z.forms) (hv : A.params.targets = Z.storedTargets)
    (hs : A.base.size = Z.size) (t y w : PTm n)
    (hd : Γ ⊢[PRAAx] lt zero (inst1 A.base.size y))
    (h : Γ ⊢[PRAAx] aligned A Z B t y)
    (e : Γ ⊢[PRAAx] inst2 (test A Z B radius) w (pairT t y) ≐ zero) :
    Γ ⊢[PRAAx] inst2 (SpreadNeighborBox.check A.compact radius) w (pairT t y) ≐ zero := by
  unfold test at e
  rw [Basis.check_at] at e
  refine (SpreadNeighborBox.check_at _ _ _ _ _).eqTrans
    ((A.unscaled_cost Z hf hv hs _ _ _ _ _ hd).eqTrans (complete ?_))
  refine ordinary A Z B _ _ _ hd h ?_
  have s := sound e
  ipra_rw [← size_at A t y] using [subst_shell,SpreadNeighborBox.subst_vector]
  exact s

#print axioms stored_hit

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadNeighborCoefficientCount
