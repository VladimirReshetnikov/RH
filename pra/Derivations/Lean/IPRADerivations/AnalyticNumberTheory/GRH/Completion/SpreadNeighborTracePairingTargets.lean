import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadNeighborTraceBasisBox
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadNeighborOrdinaryDensity

/-! A squared norm times the unit has one nonzero coefficient.
The simultaneous trace targets are obtained from the first
column of the trace pairing, even for singular pairings. -/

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

open GaussianRationalMatrixFiniteSums (scalar_body_at subst_scalarData)
open GaussianRationalRightMapRank (right_map_cell)
open SpreadNeighborSeries.Family.Regular (target_at)
open GaussianRationalPowerAlgebra (qmul_commutative)

def lift (P : PTm 1) : PTm 1 := inst1 P (sndT (var 0))

theorem lifted_at (P : PTm 1) (i z : PTm n) :
    Γ ⊢[PRAAx] inst1 (lift P) (pairT i z) ≐ inst1 P z := by
  change Γ ⊢[PRAAx] Syn.subst ![pairT i z] (lift P) ≐ _
  simp only [lift,subst_inst1,subst_sndT,Syn.subst_var,Matrix.cons_val_zero]
  ipra_rw [snd_pair] using [subst_inst1]

theorem lifted_target (P : PTm 1) (ℓ i z : PTm n) :
    Γ ⊢[PRAAx] inst2 (targets (lift P)) ℓ (pairT i z) ≐ inst2 (targets P) ℓ z := by
  rw [target_at,target_at]
  ipra_rw [lifted_at] using [subst_signed]

theorem first_column (W F P : PTm 1) (i z : PTm n) (hi : Γ ⊢[PRAAx] lt i (inst1 F z)) :
    Γ ⊢[PRAAx] inst2 (targetRows (targets P) W F) i z ≐
      qmul (signed (inst1 P z*inst1 P z) zero) (cell (inst1 W z) i zero) := by
  rw [target_rows_at]
  have p := lifted_at (Γ := Γ) P i z
  have u := price (lift P) (weights W) _ (pairT i z) (le_trans (Common.one_le_succ _) hi)
  refine (right_map_cell _ _ _ _ _ _ _ hi (le_refl one)).eqTrans (Prf.eqTrans ?_
    (u.eqTrans ((qmul_commutative _ _).eqTrans
      (qmul_congr (signed_congr_parts (congrMul p p) (.eqRefl _)) (weights_at _ _ _ _)))))
  refine GaussianRationalFiniteSum.sum_congr_bounded _ _ _ _ _ ?_
  ipra_enter [hk] using [subst_scalarData,subst_inst1,subst_goals]
  rw [expected_at]
  exact (scalar_body_at _ _ _ _ _).eqTrans (qmul_congr (weights_at _ _ _ _).eqSymm
    ((goals_at _ _ _ _ hk).eqTrans (lifted_target _ _ _ _).eqSymm))

theorem trace_targets (B : Structure) (F P : PTm 1) (i z : PTm n)
    (hi : Γ ⊢[PRAAx] lt i (inst1 F z)) :
    Γ ⊢[PRAAx] inst2 (traceTargets B F P) i z ≐
      qmul (signed (inst1 P z*inst1 P z) zero) (cell (traceMatrix B F z) i zero) := by
  refine (first_column _ _ _ _ _ hi).eqTrans ?_
  rw [Basis.program_at]
  exact .eqRefl _

#print axioms trace_targets

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadNeighborCoefficientCount
