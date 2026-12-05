import IPRADerivations.AnalyticNumberTheory.GRH.HeckeColength.Smith.Inverse.HeckeColengthSmithBackwardStep
import IPRADerivations.AnalyticNumberTheory.GRH.HeckeColength.Smith.Inverse.HeckeColengthSmithBackwardTest
import IPRADerivations.AnalyticNumberTheory.GRH.HeckeColength.Smith.Projection.HeckeColengthSmithKilledColumnTest

/-! Advance the single-column backward agreement test after restoring
one more row of the actual original basis. -/

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.HeckeColengthSmithBackwardProjectionStage

open_ipra exports
open LeanProofs.IPRA.Analysis.GaussianPolynomialDeterminantTerms (cell subst_cell)
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry)
open HeckeColengthMonicTensor (monicProductWord subst_monicProductWord)
open HeckeColengthPackedMinor (modulus width)
open HeckeColengthRawPivotUnitReading (raw_packet_modulus_positive)
open HeckeColengthResidueMatrixProduct (residueMatrixProductRect subst_residueMatrixProductRect)
open HeckeColengthResidueUnitDeterminant (rawPacketFromTensor subst_rawPacketFromTensor)
open HeckeColengthSmithBackwardBasis (smithBasisBackward subst_smithBasisBackward)
open HeckeColengthSmithBackwardStep (monic_smith_backward_step_at)
open HeckeColengthSmithBackwardTest
  (smithBackwardProjectionBit subst_smithBackwardProjectionBit smith_backward_projection_reflect)
open HeckeColengthSmithBasisPrefix (smithBasisPrefix subst_smithBasisPrefix smithEmittedBasis subst_smithEmittedBasis)
open HeckeColengthSmithKilledColumnTest (shiftTwo zeroColumnContext zero_column_hyp
  zero_column_row_bound zero_column_digit_bound)

set_option autoImplicit false
set_option maxHeartbeats 890000

variable {k : ℕ} {Γ : List (Fm PTm k)}

/-- The previous column agreement certificate advances through the
actual backward coefficient program on the same emitted basis. -/
theorem monic_smith_backward_projection_step (q D F S p H A n U s j : PTm k)
    (hq : Γ ⊢[PRAAx] le two q) (hD : Γ ⊢[PRAAx] le one D) (hF : Γ ⊢[PRAAx] lt F (pw q D))
    (live : Γ ⊢[PRAAx] lt s n) (hj : Γ ⊢[PRAAx] lt j n) :
    let C := monicProductWord q D F
    let P := rawPacketFromTensor q D C S
    (Γ ⊢[PRAAx] smithBackwardProjectionBit P C p H A n U s j ≐ one) →
    (Γ ⊢[PRAAx] smithBackwardProjectionBit P C p H A n U (succ s) j ≐ one) := by
  intro C P input
  refine (smith_backward_projection_reflect P C p H A n U (succ s) j).iffMpr ?_
  ipra_enter [hi, hl] with [hq, hD, hF, live, hj, input] using [C, P, modulus, width]
  exact (congrAp2 remF
    (monic_smith_backward_step_at _ _ _ _ _ _ _ _ _ _ _ _ _ hq hD hF live hi hj hl
      ((smith_backward_projection_reflect _ _ _ _ _ _ _ _ _).iffMp input))
    (.eqRefl _)).eqTrans
    (rem_rem' _ (Common.pos_of_one_le (raw_packet_modulus_positive _ _ _ _ (le_trans le_one_two hq))))

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.HeckeColengthSmithBackwardProjectionStage
