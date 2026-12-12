import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadNeighborTraceClassBinaryMinor
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadNeighborTraceClassBinaryFamily

/-! The discriminant used at every split prime is computed from
the Gram table. Evaluate its Laplace expansion and read the
signed integer back through the exact discriminant program. -/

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

open SpreadNeighborOrdinaryBlock (block block00 block01 block10 block11)
open SpreadNeighborTraceFamily.Family (discriminantOf)
open GaussianRationalSyntheticDivision (qadd_congr qzero_add)
open GaussianScalarDeterminant (scalarDet subst_scalarDet scalar_det_canonical)
open GaussianScalarDeterminantLaplace (last_row_expansion expansion_body_at)
open SpreadNeighborBlockDeterminant (corner)
open SourceCoefficientReductionSignedScalar (signed_add signed_congr signed_canonical)
open GaussianTranslatedNonconstant (recode_eq)

theorem det_square {M a b c d : PTm n}
    (aa : Γ ⊢[PRAAx] cell M zero zero ≐ signed a zero)
    (ab : Γ ⊢[PRAAx] cell M zero one ≐ signed b zero)
    (ba : Γ ⊢[PRAAx] cell M one zero ≐ signed c zero)
    (bb : Γ ⊢[PRAAx] cell M one one ≐ signed d zero) :
    Γ ⊢[PRAAx] scalarDet M two ≐ signed (d*a) (c*b) := by
  have e := minus_times minus_sign ba (left_minor ab)
  have f := times_signed (diagonal_sign one) bb ((corner M one).eqTrans (singleton aa))
  refine (last_row_expansion M one).eqTrans ((GaussianRationalFiniteSum.sum_succ _ _ _).eqTrans ?_)
  refine (qadd_congr ?_ ((expansion_body_at _ _ _).eqTrans f)).eqTrans
    ((signed_add zero (c*b) (d*a) zero).eqTrans (signed_congr (by ipra_ring)))
  exact (GaussianRationalFiniteSum.sum_succ _ _ _).eqTrans
    ((qadd_congr (GaussianRationalFiniteSum.sum_zero _ _) ((expansion_body_at _ _ _).eqTrans e)).eqTrans
      (qzero_add _ (signed_canonical _ _)))

theorem block_det : Γ ⊢[PRAAx] scalarDet (block : PTm n) two ≐ signed (num 9239) zero := by
  refine (det_square (block00.eqTrans (natural_signed _)) (block01.eqTrans (natural_signed _))
    (block10.eqTrans (natural_signed _)) (block11.eqTrans (natural_signed _))).eqTrans ?_
  exact signed_congr (by ipra_ring)

theorem read_det {M N D : PTm n} (h : Γ ⊢[PRAAx] scalarDet M N ≐ signed D zero) :
    Γ ⊢[PRAAx] discriminantOf M N ≐ D := by
  have v := (recode_eq _ (scalar_det_canonical _ _)).eqTrans h
  unfold discriminantOf SpreadNeighborScalar.plus SpreadNeighborScalar.minus
  dsimp only
  ipra_rw [v]
  exact Basis.read_numerator _

theorem binary_disc (S : PTm 1) (X : PTm 2) (x : PTm n) :
    Γ ⊢[PRAAx] inst1 (binary S X).measured.discriminant x ≐ num 9239 := by
  rw [SpreadNeighborTraceFamily.Family.measured_at,reference_at]
  apply read_det
  ipra_rw [width_at] using [subst_scalarDet]
  exact block_det

#print axioms binary_disc

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadNeighborCoefficientCount
