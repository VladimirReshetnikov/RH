import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadNeighborTraceClassInstalled

/-! Choose T to be the actual integral trace tuple of the
reference lattice. Its transported form agrees cell by cell
with the unscaled equations of the compact representative.
This permits exact equality of the two box counts. -/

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
open SpreadNeighborBox (cost subst_vector)
open SpreadNeighborShellCheck (trace_at)

def native (Z : Family) : PTm 2 :=
  inst2 Z.reference (var 0) (sndT (sndT (sndT (var 1))))

theorem native_at (Z : Family) (j t y : PTm n) :
    Γ ⊢[PRAAx] trace (native Z) j (pairT t y) ≐ inst2 Z.reference j (sndT y) := by
  unfold trace
  change Γ ⊢[PRAAx] Syn.subst ![j,pairT zero (pairT t y)] (native Z) ≐ _
  simp only [native,subst_inst2,subst_sndT,Syn.subst_var,Matrix.cons_val_zero,Matrix.cons_val_one]
  ipra_rw* [snd_pair] using [subst_inst2]

theorem native_equation (A : Program) (Z : Family) (j t i x : PTm n) :
    let z := pairT t (pairT i x)
    Γ ⊢[PRAAx] trace (installed A Z (native Z)) j z ≐
      trace (A.ordinaryForms Z.generated) j z := by
  dsimp only
  refine (installed_at _ _ _ _ _ _).eqTrans (Prf.eqTrans ?_
    ((Z.generated_at j (A.reprAt t (pairT i x)) i x).eqSymm.eqTrans
      (A.ordinary_forms_at Z.generated j t _).eqSymm))
  unfold transformed
  dsimp only
  ipra_rw [native_at,snd_pair] using [subst_pull,subst_tiles,subst_width,subst_inst2]

theorem native_cost (A : Program) (Z : Family) (M N R w t i x : PTm n) :
    let z := pairT t (pairT i x)
    Γ ⊢[PRAAx] cost (installed A Z (native Z)) Z.normTargets M N R w z ≐
      cost (A.ordinaryForms Z.generated) Z.normTargets M N R w z := by
  dsimp only [cost]
  apply sum_congr_bounded
  ipra_enter [_hj] using [subst_vector]
  refine (trace_at _ _ _ _ _ _).eqTrans (Prf.eqTrans ?_ (trace_at _ _ _ _ _ _).eqSymm)
  unfold SpreadNeighborShellCheck.rowTest SpreadNeighborSquareShell.value
  ipra_rw [native_equation] using [subst_cell,subst_pull]

#print axioms native_cost

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadNeighborCoefficientCount
