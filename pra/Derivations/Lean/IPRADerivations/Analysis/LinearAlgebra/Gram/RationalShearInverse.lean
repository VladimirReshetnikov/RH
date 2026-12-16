import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalGramFactors

/-! # Transport a right inverse through a change of the last columns

For Y = B D + V, the shear with coefficient −D recovers [B V] from
[B Y]. Apply it to the original right inverse to obtain the new one. -/

set_option autoImplicit false

namespace LeanProofs.IPRA.Analysis.RationalShearInverse

open_ipra
open RationalArgmin (rationalEq)
open RationalBlockMatrices (hcatMat)
open RationalBlockTriangular (blockUpperTri subst_blockUpperTri matNeg subst_matNeg matAdd
  matAdd_congr_matEq matAdd_assoc matAdd_comm matAdd_neg_cancel matAdd_zero_left matEq_hcatMat)
open RationalColumnShear (column_shear determinant_add)
open RationalDivision (rationalEq_trans)
open RationalGramFactors (disc)
open RationalLiftChainExchange (metricGram_congr_matEq)
open RationalLocalExceptional (matMul_neg_right)
open RationalMatrixAlgebra

variable {n : ℕ} {Γ : List (Fm PTm n)}

def adjust (D L b p q : PTm n) :=
  matMul (blockUpperTri (identityMat p) (matNeg D p q) (identityMat q) p q) L (p+q) (p+q) b

ipra_subst adjust [subst_matMul,subst_blockUpperTri,subst_identityMat,subst_matNeg]

theorem undo (B V Y D b p q : PTm n)
    (eq : Γ ⊢[PRAAx] matEq (matAdd (matMul B D b p q) V b q) Y b q) :
    Γ ⊢[PRAAx] matEq (matMul (hcatMat B Y b p q)
      (blockUpperTri (identityMat p) (matNeg D p q) (identityMat q) p q) b (p+q) (p+q))
      (hcatMat B V b p q) b (p+q) := by
  refine matEq_trans (column_shear B Y _ b p q) (matEq_hcatMat (matEq_refl B b p) ?_)
  refine matEq_trans (matAdd_congr_matEq (matMul_neg_right B D b p q) (matEq_symm eq)) ?_
  have cancel := matEq_trans (matAdd_comm _ _ b q) (matAdd_neg_cancel (Γ := Γ) (matMul B D b p q) b q)
  exact matEq_trans (matEq_symm (matAdd_assoc _ _ V b q))
    (matEq_trans (matAdd_congr_matEq cancel (matEq_refl V b q)) (matAdd_zero_left V b q))

theorem inverse (B V Y D L b p q : PTm n)
    (eq : Γ ⊢[PRAAx] matEq (matAdd (matMul B D b p q) V b q) Y b q)
    (inv : Γ ⊢[PRAAx] matEq (matMul (hcatMat B V b p q) L b (p+q) b) (identityMat b) b b) :
    Γ ⊢[PRAAx] matEq (matMul (hcatMat B Y b p q) (adjust D L b p q) b (p+q) b)
      (identityMat b) b b :=
  matEq_trans (matEq_symm (matMul_assoc _ _ L b (p+q) (p+q) b))
    (matEq_trans (matMul_congr_left L b (p+q) b (undo B V Y D b p q eq)) inv)

theorem gram (H B V Y D b p q : PTm n)
    (eq : Γ ⊢[PRAAx] matEq (matAdd (matMul B D b p q) V b q) Y b q) :
    Γ ⊢[PRAAx] rationalEq (disc H (hcatMat B Y b p q) b (p+q))
      (disc H (hcatMat B V b p q) b (p+q)) := by
  have blocks := matEq_hcatMat (matEq_refl B b p) (matEq_symm eq)
  have congr := metricGram_congr_matEq (matEq_refl H b b) blocks
  exact rationalEq_trans (determinant_congr_matEq _ _ _ congr) (determinant_add H B V D b p q)

#print axioms inverse
#print axioms gram

end LeanProofs.IPRA.Analysis.RationalShearInverse
