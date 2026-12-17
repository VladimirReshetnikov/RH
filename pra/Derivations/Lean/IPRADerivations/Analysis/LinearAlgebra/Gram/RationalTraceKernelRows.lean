import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalTraceSourceProjection

/-! # Integral coordinates on the kernel of the original negative row

The plane change sends (x,y) to (P x/N, x/N + y). When the last
coordinate vanishes, the first is P applied to the integral row −y.
Keep the other positive coordinates unchanged. -/

set_option autoImplicit false
set_option maxHeartbeats 850000

namespace LeanProofs.IPRA.Analysis.RationalIntegralPlane

open_ipra
open GaussianRationalSyntheticBounds (natCode)
open RationalBlockMatrices (blockDiagMat hcatMat vcatMat)
open RationalBlockPartitions (upper lower split_rows bot)
open RationalBlockTriangular
open RationalDivision (reciprocal rationalEq_refl)
open RationalIntegralBlocks (integerRect integer_mul integer_vcat integer_hcat integer_zero
  integer_identity integer_neg)
open RationalLocalDefect (matEq_eq_matNeg_of_matAdd_zero)
open RationalLocalExceptional (matMul_neg_left)
open RationalLocalInversion (scaleMat scaleMat_mul_right scaleMat_mul_left scaleMat_congr_matEq)
open RationalLocalJacobi (matEq_dim_congr vcatMat_assoc)
open RationalMatrixAlgebra

variable {n : ℕ} {Γ : List (Fm PTm n)} {P N h m k X : PTm n}

def keep (k h : PTm n) :=
  let b := k+(h+h)
  let last := matMul (lower h h) (lower k (h+h)) h (h+h) b
  vcatMat (upper k (h+h)) (matNeg last h b) k h b

theorem keep_integral (k h : PTm n) : Γ ⊢[PRAAx] integerRect (keep k h) (k+h) (k+(h+h)) :=
  integer_vcat (integer_hcat (integer_identity k) (integer_zero k (h+h)))
    (integer_neg (integer_mul (integer_hcat (integer_zero h h) (integer_identity h))
      (integer_hcat (integer_zero (h+h) k) (integer_identity (h+h)))))

private theorem plane_rows (P N h m X Y : PTm n) :
    let s := reciprocal (natCode N)
    let U := scaleMat s X h m
    Γ ⊢[PRAAx] matEq (matMul (change P N h) (vcatMat X Y h h m) (h+h) (h+h) m)
      (vcatMat (matMul P U h h m) (matAdd U Y h m) h h m) (h+h) m := by
  intro s U
  refine matEq_trans (matMul_vcat_left _ _ _ h h _ m) (matEq_vcatMat ?_ ?_)
  · have eq := matEq_trans (scaleMat_mul_right (Γ := Γ) s P X h h m)
      (matEq_symm (scaleMat_mul_left s P X h h m))
    exact matEq_trans (matMul_hcat_vcat _ _ X Y h h h m)
      (matEq_trans (matAdd_congr_matEq eq (matMul_zero_left h h m Y)) (matAdd_zero_right _ h m))
  have eq := matEq_trans (scaleMat_mul_right (Γ := Γ) s (identityMat h) X h h m)
    (scaleMat_congr_matEq (rationalEq_refl s) (matMul_id_left X h m))
  exact matEq_trans (matMul_hcat_vcat _ _ X Y h h h m)
    (matAdd_congr_matEq eq (matMul_id_left Y h m))

private theorem middle_rows (P N k h X m : PTm n) :
    let b := k+(h+h)
    let A := matMul (upper k (h+h)) X k b m
    let Z := matMul (lower k (h+h)) X (h+h) b m
    let U := scaleMat (reciprocal (natCode N)) (matMul (upper h h) Z h (h+h) m) h m
    let Y := matMul (lower h h) Z h (h+h) m
    Γ ⊢[PRAAx] matEq (matMul (middleChange P N k h) X b b m)
      (vcatMat (vcatMat A (matMul P U h h m) k h m) (matAdd U Y h m) (k+h) h m) (k+h+h) m := by
  intro b A Z U Y
  refine matEq_trans (matEq_dim_congr (add_assoc k h h).eqSymm (.eqRefl m) ?_)
    (matEq_symm (vcatMat_assoc A _ _ k h h m))
  refine matEq_trans (matMul_congr_right _ b b m (split_rows X k (h+h) m))
    (matEq_trans (matMul_blockDiag_vcat _ _ A Z k (h+h) m) (matEq_vcatMat (matMul_id_left A k m) ?_))
  exact matEq_trans (matMul_congr_right _ _ _ _ (split_rows Z h h m)) (plane_rows P N h m _ _)

theorem keep_on_kernel
    (hz : Γ ⊢[PRAAx] matEq (matMul (lower (k+h) h)
      (matMul (middleChange P N k h) X (k+(h+h)) (k+(h+h)) m) h (k+h+h) m) (zeroMat h m) h m) :
    let b := k+(h+h)
    let F := blockDiagMat (identityMat k) P k h
    Γ ⊢[PRAAx] matEq (matMul (middleChange P N k h) X b b m)
      (vcatMat (matMul F (matMul (keep k h) X (k+h) b m) (k+h) (k+h) m)
        (zeroMat h m) (k+h) h m) (k+h+h) m := by
  intro b F
  let Z := matMul (lower k (h+h)) X (h+h) b m
  let Y := matMul (lower h h) Z h (h+h) m
  let U := scaleMat (reciprocal (natCode N)) (matMul (upper h h) Z h (h+h) m) h m
  have rows := middle_rows (Γ := Γ) P N k h X m
  have vanish : Γ ⊢[PRAAx] matEq (matAdd U Y h m) (zeroMat h m) h m :=
    matEq_trans (matEq_symm (matEq_trans (matMul_congr_right _ h _ m rows) (bot _ _ (k+h) h m))) hz
  refine matEq_trans rows (matEq_vcatMat (matEq_symm ?_) vanish)
  refine matEq_trans (matMul_congr_right F _ _ _ (matMul_vcat_left _ _ X k h b m))
    (matEq_trans (matMul_blockDiag_vcat _ _ _ _ k h m) (matEq_vcatMat (matMul_id_left _ k m) ?_))
  exact matMul_congr_right P h h m (matEq_trans (matMul_neg_left _ X h b m)
    (matEq_trans (matNeg_congr_matEq (matMul_assoc _ _ X h (h+h) b m))
      (matEq_symm (matEq_eq_matNeg_of_matAdd_zero vanish))))

#print axioms keep_integral
#print axioms keep_on_kernel

end LeanProofs.IPRA.Analysis.RationalIntegralPlane
