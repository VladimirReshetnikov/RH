import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalGridWitnessMatrix

/-! # Lift residue agreement to a weighted integral matrix factorization -/

set_option autoImplicit false
set_option maxHeartbeats 960000
set_option maxRecDepth 11000

namespace LeanProofs.IPRA.Analysis.RationalGrid

open_ipra
open GaussianRationalRowIndependence (transpose subst_transpose)
open GaussianRationalSyntheticBounds (natCode subst_natCode)
open RationalBlockSchur (blk subst_blk)
open RationalDeterminantPrimeIntegral (integerMatrix subst_integerMatrix)
open RationalIntegralBlocks (integerBasis integerRect subst_integerBasis subst_integerRect)
open RationalLocalInversion (scaleMat subst_scaleMat scaleMat_mul_right scaleMat_congr_matEq)
open RationalMatrixAlgebra
open RationalMatrixTraceAndProjectors (matSub subst_matSub matMul_sub_right matSub_congr_matEq)
open RationalSkew (weighted subst_weighted)
open RationalStarAlgebraTraceForm (regRep subst_regRep regRep_congr_matEq regRep_sub
  isCommRatAlg subst_isCommRatAlg inRegAlg subst_inRegAlg inRegAlg_regRep blockMetric subst_blockMetric)

variable {n : ℕ} {Γ : List (Fm PTm n)}
variable {E a h L B δ M x y z N i j R S X : PTm n}
open RationalCosetCode (Family witness subst_witness congruent subst_congruent)
open RationalIntegralBlocks (integer_mul integer_regular)
open RationalDivision (rationalEq_refl)
variable {F : Family}

open RationalBlockSchur (matEq_of_blk)

theorem witness_product (act : Γ ⊢[PRAAx] acts E a L (inst1 F.matrix x) δ M (inst1 F.width x))
    (eq : Γ ⊢[PRAAx] F.equivalent (N*N) x y) :
    let h := inst1 F.width x
    let r := N*h
    let K := blockMetric δ N h
    let V := quotient F E L N x y
    let D := matSub (array F E L N h x) (array F E L N h y) r r
    Γ ⊢[PRAAx] matEq D (scaleMat (natCode M) (weighted K V K r r) r r) r r := by
  intro h r K V D
  apply matEq_of_blk _ _ N N h
  unfold D r K V h
  ipra_enter [hi,hj] with [act,eq] using [subst_acts,Family.subst_equivalent,subst_inst1,
    subst_matEq,subst_blk,subst_matSub,subst_array,subst_scaleMat,subst_natCode,subst_weighted,
    subst_blockMetric,subst_quotient]
  exact witness_block act eq hi hj

theorem factor_difference (basis : Γ ⊢[PRAAx] integerBasis E h)
    (il : Γ ⊢[PRAAx] integerMatrix L h)
    (width : Γ ⊢[PRAAx] inst1 F.width x ≐ h)
    (act : Γ ⊢[PRAAx] acts E a L (inst1 F.matrix x) δ M h)
    (eq : Γ ⊢[PRAAx] F.equivalent (N*N) x y)
    (read : Γ ⊢[PRAAx] matEq X
      (matSub (array F E L N h x) (array F E L N h y) (N*h) (N*h)) (N*h) (N*h)) :
    let r := N*h
    let K := blockMetric δ N h
    let V := quotient F E L N x y
    Γ ⊢[PRAAx] integerRect V r r ⋏ matEq X (scaleMat (natCode M) (weighted K V K r r) r r) r r := by
  ipra_rw [← width] at basis using [subst_integerBasis]
  ipra_rw [← width] at il using [subst_integerMatrix]
  ipra_rw [← width] at act using [subst_acts]
  have iv := quotient_integer basis il eq
  have e := witness_product act eq
  ipra_rw [width] at iv using [subst_integerRect,subst_quotient]
  ipra_rw [width] at e using [subst_matEq,subst_matSub,subst_array,subst_scaleMat,subst_weighted,
    subst_blockMetric,subst_quotient]
  exact .andI iv (matEq_trans read e)

#print axioms factor_difference

end LeanProofs.IPRA.Analysis.RationalGrid
