import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalTraceKernelSection

/-! # Recovery of the entire middle block on the negative kernel

The section after projection recovers any family satisfying x + Ny = 0.
No division or nonsingularity hypothesis is needed for this direction. -/

set_option autoImplicit false
set_option maxHeartbeats 950000

namespace LeanProofs.IPRA.Analysis.RationalIntegralPlane

open_ipra
open GaussianRationalSyntheticBounds (natCode)
open RationalBlockMatrices (vcatMat)
open RationalBlockPartitions (upper lower top bot split_rows)
open RationalBlockTriangular (matNeg matNeg_congr_matEq matMul_vcat_left zeroMat matEq_vcatMat
  matMul_hcat_vcat matMul_zero_left matAdd_zero_left matAdd_congr_matEq matAdd_neg_cancel)
open RationalDivision (rationalEq_refl)
open RationalLocalDefect (matEq_eq_matNeg_of_matAdd_zero)
open RationalLocalExceptional (matMul_neg_left scaleMat_neg)
open RationalLocalInversion (scaleMat scaleMat_mul_right scaleMat_congr_matEq)
open RationalMatrixAlgebra

variable {n : ℕ} {Γ : List (Fm PTm n)} {N k h m X : PTm n}

private theorem read_middle (U V Y k h m : PTm n) :
    let Z := vcatMat V Y h h m
    Γ ⊢[PRAAx] matEq (matMul (keep k h) (vcatMat U Z k (h+h) m) (k+h) (k+(h+h)) m)
      (vcatMat U (matNeg Y h m) k h m) (k+h) m := by
  intro Z
  let A := vcatMat U Z k (h+h) m
  refine matEq_trans (matMul_vcat_left _ _ _ k h _ m)
    (matEq_vcatMat (top U Z k (h+h) m) (matEq_trans (matMul_neg_left _ A _ _ _) ?_))
  exact matNeg_congr_matEq (matEq_trans (matMul_assoc _ _ A h (h+h) (k+(h+h)) m)
    (matEq_trans (matMul_congr_right _ _ _ _ (bot U Z k (h+h) m)) (bot V Y h h m)))

private theorem write_middle (N U Y k h m : PTm n) :
    let V := matNeg (scaleMat (natCode N) Y h m) h m
    let W := vcatMat U (matNeg Y h m) k h m
    Γ ⊢[PRAAx] matEq (matMul (middleSection N k h) W (k+(h+h)) (k+h) m)
      (vcatMat U (vcatMat V Y h h m) k (h+h) m) (k+(h+h)) m := by
  intro V W
  have row := bot (Γ := Γ) U (matNeg Y h m) k h m
  refine matEq_trans (matMul_vcat_left _ _ W k (h+h) _ m) (matEq_vcatMat (top _ _ k h m)
    (matEq_trans (matMul_vcat_left _ _ W h h _ m) (matEq_vcatMat ?_ ?_)))
  · exact matEq_trans (scaleMat_mul_right _ _ W h (k+h) m)
      (matEq_trans (scaleMat_congr_matEq (rationalEq_refl _) row) (scaleMat_neg _ Y h m))
  exact matEq_trans (matMul_neg_left _ W h (k+h) m) (matEq_trans (matNeg_congr_matEq row)
    (matEq_symm (matEq_eq_matNeg_of_matAdd_zero (matAdd_neg_cancel Y h m))))

private theorem solve_middle {U V Y : PTm n}
    (hz : Γ ⊢[PRAAx] matEq (matMul (lastBlock N k h)
      (vcatMat U (vcatMat V Y h h m) k (h+h) m) h (k+(h+h)) m) (zeroMat h m) h m) :
    Γ ⊢[PRAAx] matEq V (matNeg (scaleMat (natCode N) Y h m) h m) h m := by
  have prod := matEq_trans (scaleMat_mul_right (Γ := Γ) (natCode N) (identityMat h) Y h h m)
    (scaleMat_congr_matEq (rationalEq_refl _) (matMul_id_left Y h m))
  refine matEq_eq_matNeg_of_matAdd_zero (matEq_trans (matEq_symm ?_) hz)
  refine matEq_trans (matMul_hcat_vcat _ _ _ _ h k (h+h) m)
    (matEq_trans (matAdd_congr_matEq (matMul_zero_left _ _ _ _) ?_) (matAdd_zero_left _ h m))
  exact matEq_trans (matMul_hcat_vcat _ _ V Y h h h m) (matAdd_congr_matEq (matMul_id_left V h m) prod)

theorem recover_middle
    (hz : Γ ⊢[PRAAx] matEq (matMul (lastBlock N k h) X h (k+(h+h)) m) (zeroMat h m) h m) :
    let b := k+(h+h)
    Γ ⊢[PRAAx] matEq (matMul (middleSection N k h) (matMul (keep k h) X (k+h) b m) b (k+h) m)
      X b m := by
  intro b
  let U := matMul (upper k (h+h)) X k b m
  let Z := matMul (lower k (h+h)) X (h+h) b m
  let V := matMul (upper h h) Z h (h+h) m
  let Y := matMul (lower h h) Z h (h+h) m
  have rows := matEq_trans (split_rows (Γ := Γ) X k (h+h) m)
    (matEq_vcatMat (matEq_refl U k m) (split_rows Z h h m))
  have value := solve_middle (matEq_trans (matMul_congr_right _ _ _ _ (matEq_symm rows)) hz)
  have keepEq := matEq_trans (matMul_congr_right (keep k h) (k+h) b m rows) (read_middle U V Y k h m)
  exact matEq_trans (matMul_congr_right _ b (k+h) m keepEq) (matEq_trans (write_middle N U Y k h m)
    (matEq_symm (matEq_trans rows (matEq_vcatMat (matEq_refl U k m)
      (matEq_vcatMat value (matEq_refl Y h m))))))

#print axioms recover_middle

end LeanProofs.IPRA.Analysis.RationalIntegralPlane
