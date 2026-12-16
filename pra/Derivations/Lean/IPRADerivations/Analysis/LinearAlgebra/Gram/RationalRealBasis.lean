import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalRealRestriction
import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalBorderComplement
import IPRADerivations.Analysis.LinearAlgebra.Local.RationalCongruenceRows
import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalBlockPartitions
import IPRADerivations.Analysis.RationalArithmetic.FiniteSums.RationalIdentities.NaturalProducts

/-! # Explicit projection onto the fixed part of a quadratic extension

The first rows of the inverse of [J, K] recover the fixed coordinates.
The projection obtained by retaining them is I − (2I)⁻¹(I − C),
as seen by evaluating both maps on the basis. -/

set_option autoImplicit false

namespace LeanProofs.IPRA.Analysis.RationalCoupled

open_ipra
open GaussianPolynomialDeterminantTerms (cell subst_cell)
open GaussianRationalSyntheticBounds (natCode natCode_congr subst_natCode)
open RationalAlgebra (multiply_congr)
open RationalArgmin (rationalEq subst_rationalEq)
open RationalArithmetic (multiply add)
open RationalBlockMatrices (hcatMat subst_hcatMat)
open RationalBlockPartitions (upper subst_upper)
open RationalBlockTriangular (matAdd matAdd_at subst_matAdd matAdd_congr_matEq
  matNeg matAdd_neg_cancel matEq_hcatMat matMul_zero_right zeroMat subst_zeroMat)
open RationalBorderMetric (nonzero_of_abs)
open RationalBorderScale (border subst_border border_abs)
open RationalDivision (rationalEq_trans rationalEq_add_congr rationalEq_of_eq
  rationalEq_recode multiply_one_left)
open RationalKernelProduct (scalar_rows)
open RationalLocalDefect (matEq_eq_matNeg_of_matAdd_zero)
open RationalLocalInversion (scaleMat scaleMat_at subst_scaleMat)
open RationalLocalLattice (matMul_hcat_right)
open RationalMatrixAlgebra
open RationalMatrixTraceAndProjectors (matSub matSub_self matSub_zero_right matSub_congr_matEq
  matMul_sub_left)
open RationalNaturalProducts (multiply_split_nat)
open RationalPositiveDefiniteInverse (ratInv subst_ratInv ratInv_mul_left ratInv_mul_right)
open RationalPrimeValuation (nonzero)
open RationalScalarDeterminantGaussianEmbedding (determinant)
open RationalStarAlgebraTraceForm (regRep subst_regRep)

variable {n : ℕ} {Γ : List (Fm PTm n)}
variable {E C h f J K i : PTm n}

def halfId (h : PTm n) := ratInv (border two h) h

def realReader (E h f J i : PTm n) :=
  matMul (upper f f) (ratInv (hcatMat J (matMul (regRep E h i) J h h f) h f f) h) f h h

ipra_subst halfId [subst_ratInv,subst_border]
ipra_subst realReader [subst_matMul,subst_upper,subst_ratInv,subst_hcatMat,subst_regRep]

private theorem double_scalar (x : PTm n) :
    Γ ⊢[PRAAx] rationalEq (multiply (natCode two) x) (add x x) := by
  have oneX := rationalEq_trans (rationalEq_of_eq (multiply_one_left (Γ := Γ) x)) (rationalEq_recode x)
  refine rationalEq_trans (rationalEq_of_eq ?_) (rationalEq_add_congr oneX oneX)
  exact (multiply_congr (natCode_congr (by ipra_ring)) (.eqRefl x)).eqTrans (multiply_split_nat x one one)

theorem double_matrix (K h f : PTm n) :
    Γ ⊢[PRAAx] matEq (scaleMat (natCode two) K h f) (matAdd K K h f) h f := by
  unfold matEq matEqRow
  ipra_enter [hi,hj] using [subst_scaleMat,subst_natCode,subst_cell,subst_rationalEq,subst_matAdd]
  exact rationalEq_trans (rationalEq_of_eq (scaleMat_at _ _ _ _ _ _ hi hj))
    (rationalEq_trans (double_scalar _) (rationalEq_of_eq (matAdd_at _ _ _ _ _ _ hi hj).eqSymm))

private def projection (C h : PTm n) :=
  matSub (identityMat h) (matMul (halfId h) (matSub (identityMat h) C h h) h h h) h h

private theorem proj_fixed (fixed : Γ ⊢[PRAAx] matEq (matMul C J h h f) J h f) :
    Γ ⊢[PRAAx] matEq (matMul (projection C h) J h h f) J h f := by
  have sub := matEq_trans (matMul_sub_left (identityMat h) C J h h f)
    (matEq_trans (matSub_congr_matEq (matMul_id_left J h f) fixed) (matSub_self J h f))
  have kill := matEq_trans (matMul_assoc (halfId h) _ J h h h f)
    (matEq_trans (matMul_congr_right _ h h f sub) (matMul_zero_right h h f _))
  exact matEq_trans (matMul_sub_left _ _ J h h f)
    (matEq_trans (matSub_congr_matEq (matMul_id_left J h f) kill) (matSub_zero_right J h f))

private theorem proj_anti (anti : Γ ⊢[PRAAx] matEq (matMul C K h h f) (matNeg K h f) h f) :
    Γ ⊢[PRAAx] matEq (matMul (projection C h) K h h f) (zeroMat h f) h f := by
  have twice := matEq_trans (scalar_rows (Γ := Γ) two K f h) (double_matrix K h f)
  have sub := matEq_trans (matMul_sub_left (identityMat h) C K h h f)
    (matSub_congr_matEq (matMul_id_left K h f) anti)
  have neg := matEq_eq_matNeg_of_matAdd_zero (matAdd_neg_cancel (Γ := Γ) K h f)
  have diff := matEq_trans sub (matEq_trans (matAdd_congr_matEq
    (matEq_refl K h f) (matEq_symm neg)) (matEq_symm twice))
  have nz := nonzero_of_abs (pw_one_le (Γ := Γ) Common.one_le_two h) (border_abs two h)
  have undo := matEq_trans (matMul_assoc (halfId h) _ K h h h f)
    (matEq_trans (matMul_congr_right _ h h f diff) (matEq_trans
      (matEq_symm (matMul_assoc _ _ K h h h f)) (matEq_trans
        (matMul_congr_left K h h f (ratInv_mul_left _ h nz)) (matMul_id_left K h f))))
  exact matEq_trans (matMul_sub_left _ _ K h h f)
    (matEq_trans (matSub_congr_matEq (matMul_id_left K h f) undo) (matSub_self K h f))

theorem real_basis (dim : Γ ⊢[PRAAx] h ≐ f+f)
    (fixed : Γ ⊢[PRAAx] matEq (matMul C J h h f) J h f)
    (anti : Γ ⊢[PRAAx] matEq (matMul C (matMul (regRep E h i) J h h f) h h f)
      (matNeg (matMul (regRep E h i) J h h f) h f) h f)
    (nz : Γ ⊢[PRAAx] nonzero (determinant (hcatMat J (matMul (regRep E h i) J h h f) h f f) h)) :
    Γ ⊢[PRAAx] fixedBasis E C h f J (realReader E h f J i) (halfId h) i := by
  let K := matMul (regRep E h i) J h h f
  let P := hcatMat J K h f f
  let Q := projection C h
  have basis : Γ ⊢[PRAAx] matEq (matMul Q P h h (f+f))
      (matMul J (upper f f) h f (f+f)) h (f+f) := by
    refine matEq_trans (matMul_hcat_right Q J K h h f f)
      (matEq_trans (matEq_hcatMat (proj_fixed fixed) (proj_anti anti)) ?_)
    exact matEq_symm (matEq_trans (matMul_hcat_right J (identityMat f) (zeroMat f f) h f f f)
      (matEq_hcatMat (matMul_id_right J h f) (matMul_zero_right h f f J)))
  ipra_rw [← dim] at basis using [subst_matEq,subst_matMul]
  refine .andI dim (.andI fixed (.andI ?_ nz))
  refine matEq_trans (matEq_symm (matMul_assoc J (upper f f) (ratInv P h) h f h h))
    (matEq_trans (matMul_congr_left _ h h h (matEq_symm basis)) ?_)
  exact matEq_trans (matMul_assoc Q P (ratInv P h) h h h h)
    (matEq_trans (matMul_congr_right Q h h h (ratInv_mul_right P h nz)) (matMul_id_right Q h h))

#print axioms double_matrix
#print axioms real_basis

end LeanProofs.IPRA.Analysis.RationalCoupled
