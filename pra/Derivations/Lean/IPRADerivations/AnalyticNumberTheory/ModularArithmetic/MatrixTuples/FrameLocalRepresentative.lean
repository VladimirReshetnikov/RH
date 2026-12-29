import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalBlockSimilarity
import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.MatrixTuples.FrameRationalPowerGrid

/-! # A local path on a quotient in its own basis

A regular field map with a rational right inverse transfers nilpotence
before reduction. The quotient K can then be read directly, at a
precision determined by K and the exponent alone. This includes an
exact change of field basis, even if the map has denominators at p. -/

set_option autoImplicit false
set_option maxHeartbeats 1190000
set_option maxRecDepth 24500

namespace LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic.PackedRectangle

open_ipra


open Primes (prime)
open LeanProofs.IPRA.Analysis
open RationalBlockAlgebraDeterminant (isBlockAlgMat isRatField isRatField_comm)
open RationalBlockTriangular (zeroMat)
open RationalCharacteristicVariation (blockTranslate blockTranslate_nilpotent fieldPowerGrid
  fieldPower_nilpotent)
open RationalCyclicAction (power)
open RationalMatrixAlgebra
open RationalMatrixScaling (subst_scalarMat)
open RationalMatrixValuation (eqAt subst_modAt)
open RationalSignedInteger (subst_natCode)
open RationalSplitColumn (unitBasisEigenrow rationalEvaluation)
open RationalStarAlgebraTraceForm (isCommRatAlg inRegAlg)
open private scalar_one from IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalCharacteristicNilpotent

variable {n : ℕ} {Γ : List (Fm PTm n)} {F : PTm 2}
  {p E u h A Z m d K L X Y W i x k B D R : PTm n}

theorem identity_reading (a : PTm n) (hp : Γ ⊢[PRAAx] prime p)
    (iw : Γ ⊢[PRAAx] integralRect p W m m) :
    Γ ⊢[PRAAx] rationalReading p a m W zero (identityMat m) (identityMat m) W := by
  have unit := integralRect_identityMat p m hp
  refine .andI unit (.andI unit (.andI iw (.andI ?_ ?_)))
  · ipra_rw [pw_zero p] using [subst_modAt,subst_scalarMat,subst_natCode]
    exact eqAt hp (matEq_trans (matMul_id_left _ _ _) (matEq_symm (scalar_one m)))
  · exact eqAt hp (matEq_trans (matMul_id_right _ _ _) (matEq_symm (matMul_id_left _ _ _)))

theorem representative_power_ne_zero (j : PTm n) (alg : Γ ⊢[PRAAx] isCommRatAlg E u h)
    (mem : Γ ⊢[PRAAx] isBlockAlgMat E u m m h K) (hz : Γ ⊢[PRAAx] inRegAlg E u h Z)
    (hp : Γ ⊢[PRAAx] prime p) (hm : Γ ⊢[PRAAx] le two m) (hi : Γ ⊢[PRAAx] lt i m)
    (row : let a := readPrecision p (blockTranslate K Z m h) (m*h) j zero
      Γ ⊢[PRAAx] unitBasisEigenrow p a E u h L)
    (iw : Γ ⊢[PRAAx] integralRect p (rationalEvaluation m h u L K) m m)
    (path : Γ ⊢[PRAAx] pathReduction F p m i x k B D R (rationalEvaluation m h u L K)) :
    Γ ⊢[PRAAx] neg (matEq (power (blockTranslate K Z m h) (m*h) j)
      (zeroMat (m*h) (m*h)) (m*h) (m*h)) :=
  reading_power_ne_zero j alg mem hz hp hm hi row (identity_reading _ hp iw) path

theorem quotient_no_fieldPowerGrid (field : Γ ⊢[PRAAx] isRatField E u h)
    (hh : Γ ⊢[PRAAx] le one h) (ha : Γ ⊢[PRAAx] isBlockAlgMat E u d d h A)
    (hz : Γ ⊢[PRAAx] inRegAlg E u h Z) (mem : Γ ⊢[PRAAx] isBlockAlgMat E u m m h K)
    (hx : Γ ⊢[PRAAx] isBlockAlgMat E u m d h X)
    (act : Γ ⊢[PRAAx] matEq (matMul K X (m*h) (m*h) (d*h))
      (matMul X A (m*h) (d*h) (d*h)) (m*h) (d*h))
    (sec : Γ ⊢[PRAAx] matEq (matMul X Y (m*h) (d*h) (m*h)) (identityMat (m*h)) (m*h) (m*h))
    (hp : Γ ⊢[PRAAx] prime p) (hm : Γ ⊢[PRAAx] le two m) (hi : Γ ⊢[PRAAx] lt i m)
    (row : let a := readPrecision p (blockTranslate K Z m h) (m*h) (d*h) zero
      Γ ⊢[PRAAx] unitBasisEigenrow p a E u h L)
    (iw : Γ ⊢[PRAAx] integralRect p (rationalEvaluation m h u L K) m m)
    (path : Γ ⊢[PRAAx] pathReduction F p m i x k B D R (rationalEvaluation m h u L K)) :
    Γ ⊢[PRAAx] neg (fieldPowerGrid A Z d h) := by
  have alg := isRatField_comm field
  have nz := representative_power_ne_zero (d*h) alg mem hz hp hm hi row iw path
  ipra_enter [grid] with [nz,alg,hz,hx,act,sec,field,hh,ha]
  exact nz.impE (blockTranslate_nilpotent alg hz hx act sec (fieldPower_nilpotent field hh ha hz grid))

#print axioms identity_reading
#print axioms representative_power_ne_zero
#print axioms quotient_no_fieldPowerGrid

end LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic.PackedRectangle
