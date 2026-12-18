import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalPulledTriangle

/-! # A commuting section of the determinant in positive dimension

A scalar t is realized by the matrix diag(t,1,…,1). This works for
all rational codes, including zero and non-normalized codes. -/

set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option maxRecDepth 18000

namespace LeanProofs.IPRA.Analysis

open_ipra
open GaussianPolynomialDeterminantTerms (cell subst_cell)
open RationalArgmin (rationalEq subst_rationalEq)
open RationalArithmetic (subst_multiply)
open RationalCyclicAction (commutes subst_commutes)
open RationalDivision (rationalEq_of_eq rationalEq_trans rationalEq_recode multiply_one_left)
open RationalLocalInversion (scalarMat subst_scalarMat determinant_scalarMat
  scaleMat_eq_mul_left scaleMat_eq_mul_right)
open RationalMatrixAlgebra
open RationalScalarDeterminantGaussianEmbedding (determinant subst_determinant)
open RationalScalarPowerGaussianEmbedding (power_zero power_succ)

variable {n : ℕ} {Γ : List (Fm PTm n)} {A B C D p q i j : PTm n}

namespace RationalBlockMatrices

open private ipra_add_monus_lt from IPRADerivations.Analysis.LinearAlgebra.Local.RationalBlockMatrices

private theorem congr_at (a : Γ ⊢[PRAAx] matEq A C p p) (b : Γ ⊢[PRAAx] matEq B D q q)
    (hi : Γ ⊢[PRAAx] lt i (p + q)) (hj : Γ ⊢[PRAAx] lt j (p + q)) :
    Γ ⊢[PRAAx] rationalEq (cell (blockDiagMat A B p q) i j)
      (cell (blockDiagMat C D p q) i j) := by
  refine .orE (lt_or_le i p) (.orE (lt_or_le j p) ?_ ?_) (.orE (lt_or_le j p) ?_ ?_)
  · exact rationalEq_trans (rationalEq_of_eq (blockDiagMat_tl A B p q i j Prf.hyp1 Prf.hyp0))
      (rationalEq_trans (matEq_at a.wk.wk Prf.hyp1 Prf.hyp0)
        (rationalEq_of_eq (blockDiagMat_tl C D p q i j Prf.hyp1 Prf.hyp0).eqSymm))
  · exact rationalEq_of_eq ((blockDiagMat_tr A B p q i j Prf.hyp1 Prf.hyp0 hj.wk.wk).eqTrans
      (blockDiagMat_tr C D p q i j Prf.hyp1 Prf.hyp0 hj.wk.wk).eqSymm)
  · exact rationalEq_of_eq ((blockDiagMat_bl A B p q i j Prf.hyp1 hi.wk.wk Prf.hyp0).eqTrans
      (blockDiagMat_bl C D p q i j Prf.hyp1 hi.wk.wk Prf.hyp0).eqSymm)
  · exact rationalEq_trans (rationalEq_of_eq
      (blockDiagMat_br A B p q i j Prf.hyp1 hi.wk.wk Prf.hyp0 hj.wk.wk))
      (rationalEq_trans (matEq_at b.wk.wk (ipra_add_monus_lt Prf.hyp1 hi.wk.wk)
        (ipra_add_monus_lt Prf.hyp0 hj.wk.wk)) (rationalEq_of_eq
          (blockDiagMat_br C D p q i j Prf.hyp1 hi.wk.wk Prf.hyp0 hj.wk.wk).eqSymm))

theorem blockDiagMat_congr_matEq (a : Γ ⊢[PRAAx] matEq A C p p) (b : Γ ⊢[PRAAx] matEq B D q q) :
    Γ ⊢[PRAAx] matEq (blockDiagMat A B p q) (blockDiagMat C D p q) (p + q) (p + q) := by
  unfold matEq matEqRow
  ipra_enter [hi,hj] with [a,b] using [subst_matEq,subst_blockDiagMat,subst_cell,subst_rationalEq]
  exact congr_at a b hi hj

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
