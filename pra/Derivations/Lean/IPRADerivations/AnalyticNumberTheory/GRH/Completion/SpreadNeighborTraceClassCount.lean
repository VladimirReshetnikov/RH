import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadNeighborTraceClassBox

/-! A failed coefficient test may become a successful trace test.
Only retention of successful words is needed to compare the
counts, so we do not need the trace pairing to be invertible. -/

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
open SpreadNeighborBox (subst_base)

open LeanProofs.IPRA.Signum (sg sg_zero)

private theorem bit {a b : PTm n} (h : Γ ⊢[PRAAx] (a ≐ zero ⟶ b ≐ zero)) :
    Γ ⊢[PRAAx] le (sg (eqb a zero)) (sg (eqb b zero)) := by
  ipra_rcases eq_or_ne a zero as e | e with [h]
  · ipra_rw [e,h.impE e]
    exact le_refl _
  · ipra_rw [eqb_of_ne e]
    exact le_congr sg_zero.eqSymm (.eqRefl _) (zero_le _)

theorem stored_count (A : Program) (Z : Family) (B : Structure) (radius : PTm 1)
    (hf : A.base.forms = Z.forms) (hv : A.params.targets = Z.storedTargets)
    (hs : A.base.size = Z.size) (t y : PTm n)
    (hd : Γ ⊢[PRAAx] lt zero (inst1 A.base.size y))
    (h : Γ ⊢[PRAAx] aligned A Z B t y) :
    Γ ⊢[PRAAx] le (inst2 (count A Z B radius) t y) (inst2 (A.storedCount radius) t y) := by
  unfold count SpreadNeighborRankWeights.Program.storedCount
  rw [SpreadNeighborBox.count_at,SpreadNeighborBox.count_at]
  unfold SpreadNeighborBox.size rank
  apply sum_le_params
  ipra_enter [_hw] with [hd,h] using [subst_inst1,subst_base,subst_aligned]
  rw [inst2_sgB,inst2_sgB,inst2_eqK,inst2_eqK]
  rw [SumTactics.inst2_zero]
  refine bit ?_
  apply Prf.impI
  apply stored_hit A Z B radius hf hv hs _ _ _ hd.wk h.wk
  exact Prf.hyp0

#print axioms stored_count

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadNeighborCoefficientCount
