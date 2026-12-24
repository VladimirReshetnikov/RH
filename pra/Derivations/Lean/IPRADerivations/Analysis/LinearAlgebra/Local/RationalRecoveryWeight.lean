import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalHeightRecovery
import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalProductKernel
import IPRADerivations.Analysis.LinearAlgebra.Local.RationalDualClearing
import IPRADerivations.Analysis.LinearAlgebra.Local.RationalIntegralAdjugateAux
import IPRADerivations.Analysis.LinearAlgebra.Local.RationalLiveEigenColumn
import IPRADerivations.Analysis.LinearAlgebra.Local.RationalMatrixDenominator

/-! # Positive determinant weight from an approximate left inverse -/

set_option autoImplicit false
set_option maxRecDepth 12000
set_option maxHeartbeats 2000000

namespace LeanProofs.IPRA.Analysis.RationalIntegralAdjugate

open_ipra
open RationalBlockTriangular (matAdd zeroMat)
open RationalColumnHeight (entries_height height_pos height_scale le_of_entries)
open RationalEmbeddedLength (entries entries_congr entries_mul)
open RationalImageTransport (integer_scale)
open RationalInnerInverse (kernel kernel_zero nonzero_of_kernel_zero)
open RationalIntegralBlocks (integerRect)
open RationalMatrixAlgebra
open RationalMatrixScaling (scaleMat)
open RationalSignedInteger (natCode)

variable {n : ℕ} {Γ : List (Fm PTm n)} {A T E W d S D : PTm n}

/-- A live column would force the eigenvalue to be at most the row sum bound. -/
private theorem error_vanishes (iw : Γ ⊢[PRAAx] integerRect W d d)
    (ew : Γ ⊢[PRAAx] matEq (matMul E W d d d) (scaleMat (natCode S) W d d) d d)
    (err : Γ ⊢[PRAAx] entries E d d D) (gap : Γ ⊢[PRAAx] lt (d * D) S) :
    Γ ⊢[PRAAx] matEq W (zeroMat d d) d d := by
  ipra_cases matEq_decidable W (zeroMat d d) d d as [off,on] with [iw,ew,err,gap]
  · exact off
  have data := RationalEigenColumn.eigenColumn_spec iw on ew
  have ix := data.andE₁
  have pos := height_pos data.andE₂.andE₁
  have cap := entries_congr (matEq_symm data.andE₂.andE₂)
    (entries_mul err (entries_height _ _))
  have h := le_congr (height_scale S ix) (.eqRefl _)
    (le_of_entries (integer_scale S ix) cap)
  have bad : _ ⊢[PRAAx] le S (d * D) :=
    Common.mul_cancel_le pos (le_congr (by ipra_ring) (by ipra_ring) h)
  exact lt_irrefl _ _ (lt_of_lt_of_le gap bad)

/-- On the kernel of A the error acts by the scalar S. Clearing the
kernel matrix gives integral columns for the height comparison. -/
theorem weight_of_recovery
    (eq : Γ ⊢[PRAAx] matEq (scaleMat (natCode S) (identityMat d) d d)
      (matAdd (matMul T A d d d) E d d) d d)
    (err : Γ ⊢[PRAAx] entries E d d D)
    (gap : Γ ⊢[PRAAx] lt (d * D) S) :
    Γ ⊢[PRAAx] le one (weight A d) := by
  let K := kernel A d d
  let W := scaleMat (natCode (RationalMatrixDenominator.clear K d d)) K d d
  have aw : Γ ⊢[PRAAx] matEq (matMul A W d d d) (zeroMat d d) d d := by
    dsimp only [W,K]
    ipra_mat_expr [kernel_zero (Γ := Γ) A d d]
  have ew : Γ ⊢[PRAAx] matEq (matMul E W d d d) (scaleMat (natCode S) W d d) d d := by
    refine matEq_symm (matEq_trans ?_ (matEq_trans (matMul_congr_left W d d d eq) ?_))
    · ipra_mat_expr
    · have vanish := matEq_trans (matMul_congr_right T d d d aw)
        (RationalBlockTriangular.matMul_zero_right d d d T)
      refine matEq_trans (B := matAdd (matMul T (matMul A W d d d) d d d)
        (matMul E W d d d) d d) ?_ ?_
      · ipra_mat_expr
      exact matEq_trans (RationalBlockTriangular.matAdd_congr_matEq vanish (matEq_refl _ _ _))
        (RationalBlockTriangular.matAdd_zero_left _ _ _)
  have off := error_vanishes (RationalMatrixDenominator.integer K d d) ew err gap
  apply nonzero_of_kernel_zero (A := A) (w := d)
  apply RationalLevelBasis.cancel_scale (RationalMatrixDenominator.positive K d d)
  exact matEq_trans off (by ipra_mat_expr)

#print axioms weight_of_recovery

end LeanProofs.IPRA.Analysis.RationalIntegralAdjugate
