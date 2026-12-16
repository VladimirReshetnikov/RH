import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalGridWitnessRead
import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalGridWeight

/-! # Read the scaled witness equation at one block -/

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
variable {F : Family} {Y : PTm n}

open RationalKroneckerProduct (kron_lt_mul)
open RationalBlockSchur (blk_matSub)

theorem weighted_congr (δ : PTm n) (eq : Γ ⊢[PRAAx] matEq X Y h h) :
    Γ ⊢[PRAAx] matEq (weighted δ X δ h h) (weighted δ Y δ h h) h h :=
  matMul_congr_right _ h h h (matMul_congr_left _ h h h eq)

theorem witness_block (act : Γ ⊢[PRAAx] acts E a L (inst1 F.matrix x) δ M (inst1 F.width x))
    (eq : Γ ⊢[PRAAx] F.equivalent (N*N) x y)
    (hi : Γ ⊢[PRAAx] lt i N) (hj : Γ ⊢[PRAAx] lt j N) :
    let h := inst1 F.width x
    let r := N*h
    let K := blockMetric δ N h
    let V := quotient F E L N x y
    let D := matSub (array F E L N h x) (array F E L N h y) r r
    Γ ⊢[PRAAx] matEq (blk D i j h)
      (blk (scaleMat (natCode M) (weighted K V K r r) r r) i j h) h h := by
  intro h r K V D
  have c := Family.at_column eq (kron_lt_mul hi hj)
  have w := matMul_congr_right L h h h (regRep_congr_matEq (E := E) c.andE₂)
  refine matEq_trans (blk_matSub _ _ N N h i j hi hj) ?_
  refine matEq_trans (matSub_congr_matEq (array_at F E L h x hi hj) (array_at F E L h y hi hj)) ?_
  refine matEq_trans (matEq_symm (represent_sub E L h _ _)) (matEq_trans w ?_)
  refine matEq_trans (represent_mul _ act) (matEq_symm ?_)
  exact matEq_trans (weighted_blk M δ V h hi hj) (scaleMat_congr_matEq (rationalEq_refl _)
    (weighted_congr δ (quotient_at F E L x y hi hj)))

#print axioms witness_block

end LeanProofs.IPRA.Analysis.RationalGrid
