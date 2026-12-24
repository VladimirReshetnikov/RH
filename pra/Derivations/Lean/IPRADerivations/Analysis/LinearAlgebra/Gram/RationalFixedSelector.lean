import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalSelectorGram
import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalScalingDifference
import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalMatrixTranspose

/-! # The exact Euler factor of a selector fixing every index -/

set_option autoImplicit false

namespace LeanProofs.IPRA.Analysis.RationalPermutationMatrix

open_ipra
open GaussianPolynomialDeterminantTerms (subst_cell)
open RationalArgmin (rationalEq subst_rationalEq)
open RationalDivision (subtract rationalEq_of_eq rationalEq_refl rationalEq_multiply_one_right
  rationalEq_multiply_congr rationalEq_trans)
open RationalGaussianEmbedding (scalarOne)
open RationalMatrixAlgebra (matEq matEqRow matEq_refl matEq_trans identityMat subst_identityMat
  determinant_identityMat determinant_congr_matEq)
open RationalMatrixScaling (scaleMat_congr_matEq sub_scaled determinant_scaleMat)
open RationalMatrixTraceAndProjectors (matSub_congr_matEq)
open RationalMatrixTranspose (transpose_congr_matEq transpose_identityMat)
open RationalScalarDeterminantGaussianEmbedding (determinant)
open RationalScalarPowerGaussianEmbedding (power)

variable {n : ℕ} {Γ : List (Fm PTm n)} {p : PTm 2} {N x : PTm n}

def fixesAll (p : PTm 2) (N x : PTm n) :=
  Fm.all (lt (var 0) (Syn.shift N) ⟶ inst2 p (var 0) (Syn.shift x) ≐ var 0)

ipra_subst fixesAll [Syn.shift_subst,Syn.subst_shift,subst_inst2]

theorem fixed_at {i : PTm n} (h : Γ ⊢[PRAAx] fixesAll p N x) (hi : Γ ⊢[PRAAx] lt i N) :
    Γ ⊢[PRAAx] inst2 p i x ≐ i := by
  ipra_elim h at i with [hi] using [fixesAll,subst_inst2]

theorem matrix_of_fixed (h : Γ ⊢[PRAAx] fixesAll p N x) :
    Γ ⊢[PRAAx] matEq (matrix p N x) (identityMat N) N N := by
  unfold matEq matEqRow
  ipra_enter [hi,hj] with [h] using [subst_cell,subst_identityMat,subst_rationalEq,subst_fixesAll,subst_matrix]
  apply rationalEq_of_eq
  refine (matrix_at _ _ hi hj).eqTrans ?_
  ipra_rw [fixed_at h hi] using [subst_cell]

theorem fixed_determinant (z : PTm n) (h : Γ ⊢[PRAAx] fixesAll p N x) :
    Γ ⊢[PRAAx] rationalEq (determinant (eulerFactor p N x z) N) (power (subtract scalarOne z) N) := by
  have tr := matEq_trans (transpose_congr_matEq (matrix_of_fixed h)) (transpose_identityMat N)
  have eq := matEq_trans (matSub_congr_matEq (matEq_refl (identityMat N) N N)
    (scaleMat_congr_matEq (rationalEq_refl z) tr)) (sub_scaled _ _ _ _)
  exact ipra_chain rationalEq_trans [determinant_congr_matEq _ _ _ eq,
    determinant_scaleMat _ _ _,rationalEq_multiply_congr (rationalEq_refl _) (determinant_identityMat _),
    rationalEq_multiply_one_right _]

#print axioms fixed_at
#print axioms matrix_of_fixed
#print axioms fixed_determinant

end LeanProofs.IPRA.Analysis.RationalPermutationMatrix
