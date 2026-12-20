import IPRADerivations.Core.OffsetOrder
import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalPulledTriangle

/-! # A commuting section of the determinant in positive dimension

A scalar t is realized by the matrix diag(t,1,…,1). This works for
all rational codes, including zero and non-normalized codes. -/

set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option maxRecDepth 18000

namespace LeanProofs.IPRA.Analysis

open_ipra
open RationalArgmin (rationalEq subst_rationalEq)
open RationalArithmetic (subst_multiply)
open RationalCyclicAction (commutes subst_commutes)
open RationalDivision (rationalEq_trans rationalEq_recode multiply_one_left)
open RationalLocalInversion (scalarMat subst_scalarMat determinant_scalarMat
  scaleMat_eq_mul_left scaleMat_eq_mul_right)
open RationalMatrixAlgebra
open RationalScalarDeterminantGaussianEmbedding (determinant subst_determinant)
open RationalScalarPowerGaussianEmbedding (power_zero power_succ)

variable {n : ℕ} {Γ : List (Fm PTm n)} {A B C D p q : PTm n}

namespace RationalBlockMatrices

theorem blockDiagMat_commutes (a : Γ ⊢[PRAAx] commutes A C p) (b : Γ ⊢[PRAAx] commutes B D q) :
    Γ ⊢[PRAAx] commutes (blockDiagMat A B p q) (blockDiagMat C D p q) (p + q) :=
  matEq_trans (blockDiagMat_mul _ _ _ _ _ _) (matEq_trans (blockDiagMat_congr_matEq a b)
    (matEq_symm (blockDiagMat_mul _ _ _ _ _ _)))

end RationalBlockMatrices

namespace RationalCommutingDeterminants

open RationalBlockMatrices (blockDiagMat subst_blockDiagMat blockDiagMat_commutes
  determinant_blockDiag_id_right)

def sectionMat (t d : PTm n) :=
  blockDiagMat (scalarMat t one) (identityMat (monus d one)) one (monus d one)

ipra_subst sectionMat [subst_blockDiagMat,subst_identityMat,subst_scalarMat]

theorem section_commutes {d : PTm n} (s t : PTm n) (hd : Γ ⊢[PRAAx] le one d) :
    Γ ⊢[PRAAx] commutes (sectionMat s d) (sectionMat t d) d := by
  have h : Γ ⊢[PRAAx] commutes (sectionMat s d) (sectionMat t d) (one + monus d one) :=
    blockDiagMat_commutes
      (matEq_trans (matEq_symm (scaleMat_eq_mul_left s (scalarMat t one) one one))
        (scaleMat_eq_mul_right _ _ _ _)) (matEq_refl _ _ _)
  ipra_rw [(eq_add_of_le hd).eqSymm] at h using [subst_commutes]
  exact h

theorem determinant_section {d : PTm n} (t : PTm n) (hd : Γ ⊢[PRAAx] le one d) :
    Γ ⊢[PRAAx] rationalEq (determinant (sectionMat t d) d) t := by
  have h := determinant_blockDiag_id_right (Γ := Γ) (scalarMat t one) one (monus d one)
  ipra_rw [(eq_add_of_le hd).eqSymm] at h using [subst_rationalEq,subst_determinant]
  refine rationalEq_trans h (rationalEq_trans (determinant_scalarMat _ _) ?_)
  ipra_rw [power_succ t zero,power_zero t,multiply_one_left t] using [subst_rationalEq,subst_multiply]
  exact rationalEq_recode t

#print axioms RationalBlockMatrices.blockDiagMat_congr_matEq
#print axioms RationalBlockMatrices.blockDiagMat_commutes
#print axioms section_commutes
#print axioms determinant_section

end RationalCommutingDeterminants
end LeanProofs.IPRA.Analysis
