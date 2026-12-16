import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalColumnShear

/-! # Changing the first block of a column family

Writing Z = B T + Y K gives a lower triangular change from [B,Y] to
[Z,Y]. Only T contributes to its determinant. A right inverse of [B,Y]
computes both blocks of coordinates. -/

set_option autoImplicit false

namespace LeanProofs.IPRA.Analysis.RationalJacobiCoordinates

open_ipra
open RationalArgmin (rationalEq)
open RationalArithmetic (multiply)
open RationalBlockMatrices (hcatMat subMat subst_subMat)
open RationalBlockTriangular (blockLowerTri determinant_blockLowerTri_id_right
  matAdd matAdd_congr_matEq matAdd_zero_left matEq_hcatMat matMul_hcat_vcat matMul_zero_right zeroMat)
open RationalColumnShear (add_hcat)
open RationalDivision (rationalEq_multiply_congr rationalEq_refl rationalEq_trans)
open RationalLiftChainExchange (determinant_metricGram_right_factor metricGram_congr_matEq)
open RationalLocalDefect (matEq_vcat_subMat)
open RationalLocalLattice (matMul_hcat_right)
open RationalMatrixAlgebra
open RationalMatrixTraceAndProjectors (metricGram)
open RationalScalarDeterminantGaussianEmbedding (determinant)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def top (L Z b p q : PTm n) := subMat (matMul L Z (p+q) b p) zero zero p p
def bottom (L Z b p q : PTm n) := subMat (matMul L Z (p+q) b p) p zero q p

ipra_subst top [subst_subMat,subst_matMul]
ipra_subst bottom [subst_subMat,subst_matMul]

theorem coordinates (B Y Z L b p q : PTm n)
    (inv : Γ ⊢[PRAAx] matEq (matMul (hcatMat B Y b p q) L b (p+q) b) (identityMat b) b b) :
    Γ ⊢[PRAAx] matEq Z (matAdd (matMul B (top L Z b p q) b p p)
      (matMul Y (bottom L Z b p q) b q p) b p) b p := by
  let W := hcatMat B Y b p q
  have lift := matEq_trans (matMul_congr_left Z b b p inv) (matMul_id_left Z b p)
  refine matEq_trans (matEq_symm lift) (matEq_trans (matMul_assoc W L Z b (p+q) b p) ?_)
  exact matEq_trans (matMul_congr_right W b (p+q) p (matEq_vcat_subMat _ p q p))
    (matMul_hcat_vcat B Y _ _ b p q p)

theorem change_columns (B Y Z T K b p q : PTm n)
    (eq : Γ ⊢[PRAAx] matEq Z (matAdd (matMul B T b p p) (matMul Y K b q p) b p) b p) :
    Γ ⊢[PRAAx] matEq (hcatMat Z Y b p q)
      (matMul (hcatMat B Y b p q) (blockLowerTri T K (identityMat q) p q) b (p+q) (p+q))
      b (p+q) := by
  have rows := matAdd_congr_matEq (matMul_hcat_right (Γ := Γ) B T (zeroMat p q) b p p q)
    (matMul_hcat_right Y K (identityMat q) b q p q)
  refine matEq_symm (matEq_trans (matMul_hcat_vcat B Y _ _ b p q (p+q)) (matEq_trans rows ?_))
  refine matEq_trans (add_hcat _ _ _ _ b p q) (matEq_hcatMat (matEq_symm eq) ?_)
  exact matEq_trans (matAdd_congr_matEq (matMul_zero_right b p q B) (matMul_id_right Y b q))
    (matAdd_zero_left Y b q)

theorem determinant_change (T K p q : PTm n) :
    Γ ⊢[PRAAx] rationalEq (determinant (blockLowerTri T K (identityMat q) p q) (p+q))
      (determinant T p) :=
  determinant_blockLowerTri_id_right T K p q

theorem gram_change (H B Y Z T K b p q : PTm n)
    (eq : Γ ⊢[PRAAx] matEq Z (matAdd (matMul B T b p p) (matMul Y K b q p) b p) b p) :
    Γ ⊢[PRAAx] rationalEq (determinant (metricGram H (hcatMat Z Y b p q) b (p+q)) (p+q))
      (multiply (multiply (determinant T p) (determinant T p))
        (determinant (metricGram H (hcatMat B Y b p q) b (p+q)) (p+q))) := by
  have gram := metricGram_congr_matEq (matEq_refl H b b) (change_columns B Y Z T K b p q eq)
  have det := determinant_change (Γ := Γ) T K p q
  exact rationalEq_trans (determinant_congr_matEq _ _ _ gram)
    (rationalEq_trans (determinant_metricGram_right_factor H _ _ b (p+q))
      (rationalEq_multiply_congr (rationalEq_multiply_congr det det) (rationalEq_refl _)))

#print axioms coordinates
#print axioms change_columns
#print axioms determinant_change
#print axioms gram_change

end LeanProofs.IPRA.Analysis.RationalJacobiCoordinates
