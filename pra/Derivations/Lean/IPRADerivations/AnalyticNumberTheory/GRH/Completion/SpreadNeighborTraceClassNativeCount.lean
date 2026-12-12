import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadNeighborTraceClassNative

/-! Read the actual coefficient tuple in the centered box and
preserve the zero test on every word, in both directions. The
auxiliary system used to estimate the debit is independent. -/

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

open LeanProofs.IPRA.Foundations.FilteredEnumeration (inst2_eqK rank)
open LeanProofs.IPRA.Foundations.BoundedReflection (inst2_sgB)
open SpreadNeighborBox (cost subst_cost subst_base)

def equations (A : Program) (Z : Family) (radius : PTm 1) : PTm 2 :=
  let z := var 1
  let y := sndT z
  cost (installed A Z (native Z)) Z.normTargets (inst1 A.params.forms y)
    (inst1 A.base.size y) (inst1 radius z) (var 0) z

def nativeCount (A : Program) (Z : Family) (radius : PTm 1) :=
  SpreadNeighborBox.count (equations A Z radius) radius A.base.size

theorem equations_at (A : Program) (Z : Family) (radius : PTm 1) (t w y : PTm n) :
    Γ ⊢[PRAAx] inst2 (equations A Z radius) w (pairT t y) ≐
      cost (installed A Z (native Z)) Z.normTargets (inst1 A.params.forms y)
        (inst1 A.base.size y) (inst1 radius (pairT t y)) w (pairT t y) := by
  ipra_eval [equations,subst_cost,subst_inst1]

theorem native_count (A : Program) (Z : Family) (radius : PTm 1)
    (hf : A.base.forms = Z.generated.forms) (hv : A.params.targets = Z.storedTargets)
    (hs : A.base.size = Z.size) (t i x : PTm n)
    (hd : Γ ⊢[PRAAx] lt zero (inst1 A.base.size (pairT i x))) :
    Γ ⊢[PRAAx] inst2 (A.storedCount radius) t (pairT i x) ≐
      inst2 (nativeCount A Z radius) t (pairT i x) := by
  unfold nativeCount SpreadNeighborRankWeights.Program.storedCount
  rw [SpreadNeighborBox.count_at,SpreadNeighborBox.count_at]
  unfold SpreadNeighborBox.size rank
  apply sum_congr_bounded
  ipra_enter [_hw] with [hd] using [subst_inst1,subst_base]
  rw [inst2_sgB,inst2_sgB,inst2_eqK,inst2_eqK]
  refine congrMonus (.eqRefl _) (congrMonus (.eqRefl _) (Common.congrEqb ?_ (.eqRefl _)))
  exact (SpreadNeighborBox.check_at A.compact radius _ _ _).eqTrans
    ((A.unscaled_cost Z.generated hf hv hs _ _ _ _ _ hd).eqTrans
      ((native_cost A Z _ _ _ _ _ _ _).eqSymm.eqTrans (equations_at A Z radius _ _ _).eqSymm))

#print axioms native_count

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadNeighborCoefficientCount
