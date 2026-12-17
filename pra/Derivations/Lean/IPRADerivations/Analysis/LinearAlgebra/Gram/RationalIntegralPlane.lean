import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalUnimodularGram
import IPRADerivations.Analysis.LinearAlgebra.Local.RationalIntegralInverse
import IPRADerivations.Analysis.LinearAlgebra.Local.RationalLocalExceptional
import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalBlockProducts

/-! # Integral planes with a prescribed last block

The matrix with rows (0, −I) and (−I, W) has an integral inverse
for every integral W. No inverse of W or division by 2 is needed.
-/

set_option autoImplicit false
set_option maxHeartbeats 700000

namespace LeanProofs.IPRA.Analysis.RationalIntegralPlane

open_ipra
open PairedDiscriminants (magnitude)
open RationalBlockPartitions (blocks product_inverse subst_blocks)
open RationalBlockTriangular (zeroMat matNeg matMul_zero_left matMul_zero_right
  matAdd_zero_left matAdd_zero_right matAdd_congr_matEq matAdd_neg_cancel
  matNeg_congr_matEq subst_zeroMat subst_matNeg)
open RationalDeterminantPrimeIntegral (integerMatrix determinant_denominator_one)
open RationalDivision (rationalEq_trans rationalEq_symm)
open RationalIntegralBlocks (inversePair integer_zero integer_identity integer_neg integer_hcat integer_vcat)
open RationalLocalExceptional (matMul_neg_left matMul_neg_right)
open RationalMatrixAlgebra
open RationalOrthogonalBasis (natCode_inj)
open RationalScalarDeterminantGaussianEmbedding (determinant)
open RationalUnimodularGram (abs_det)
open private abs_integer from IPRADerivations.Analysis.LinearAlgebra.Gram.RationalUnimodularGram
open private matNeg_neg from IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalOrthogonalBasis

variable {n : ℕ} {Γ : List (Fm PTm n)} {W V h : PTm n}

def plane (W h : PTm n) :=
  let J := matNeg (identityMat h) h h
  blocks (zeroMat h h) J J W h h h h

def dual (W h : PTm n) :=
  let J := matNeg (identityMat h) h h
  blocks (matNeg W h h) J J (zeroMat h h) h h h h

ipra_subst plane [subst_blocks,subst_matNeg,subst_identityMat,subst_zeroMat]
ipra_subst dual [subst_blocks,subst_matNeg,subst_identityMat,subst_zeroMat]

theorem plane_pair (iw : Γ ⊢[PRAAx] integerMatrix W h) :
    Γ ⊢[PRAAx] inversePair (plane W h) (dual W h) (h+h) := by
  let J := matNeg (identityMat h) h h
  have iz := integer_zero (Γ := Γ) h h
  have ij := integer_neg (integer_identity (Γ := Γ) h)
  refine .andI (integer_vcat (integer_hcat iz ij) (integer_hcat ij iw))
    (.andI (integer_vcat (integer_hcat (integer_neg iw) ij) (integer_hcat ij iz)) ?_)
  have flip (X : PTm n) : Γ ⊢[PRAAx] matEq (matMul J (matNeg X h h) h h h) X h h :=
    matEq_trans (matMul_neg_left _ _ h h h)
      (matEq_trans (matNeg_congr_matEq (matMul_id_left _ h h)) (matNeg_neg X h h))
  have neg := matEq_trans (matMul_neg_right (Γ := Γ) W (identityMat h) h h h)
    (matNeg_congr_matEq (matMul_id_right W h h))
  have sq := flip (identityMat h)
  apply product_inverse
  · exact matEq_trans (matAdd_congr_matEq (matMul_zero_left h h h _) sq) (matAdd_zero_left _ h h)
  · exact matEq_trans (matAdd_congr_matEq (matMul_zero_left h h h _) (matMul_zero_right h h h _))
      (matAdd_zero_left _ h h)
  · exact matEq_trans (matAdd_congr_matEq (flip W) neg) (matAdd_neg_cancel W h h)
  exact matEq_trans (matAdd_congr_matEq sq (matMul_zero_right h h h _)) (matAdd_zero_right _ h h)

theorem pair_magnitude (inv : Γ ⊢[PRAAx] inversePair W V h) :
    Γ ⊢[PRAAx] magnitude (determinant W h) ≐ one := by
  have den := determinant_denominator_one W h inv.andE₁
  exact natCode_inj (rationalEq_trans (rationalEq_symm (abs_integer _ den))
    (abs_det W V h inv.andE₁ inv.andE₂.andE₁ inv.andE₂.andE₂))

#print axioms plane_pair
#print axioms pair_magnitude

end LeanProofs.IPRA.Analysis.RationalIntegralPlane
