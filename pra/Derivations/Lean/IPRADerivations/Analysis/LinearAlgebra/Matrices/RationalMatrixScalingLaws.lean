import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalMatrixScaling
import IPRADerivations.Analysis.LinearAlgebra.Local.RationalMatrixAlgebra

/-! # Scalar multiplication of rectangular rational matrices

Scalar multiplication acts on either side of a product. The Gaussian
embedding identifies a scalar matrix with a constant Gaussian diagonal,
so its determinant follows from the diagonal determinant formula.
-/

set_option autoImplicit false
set_option maxHeartbeats 400000

namespace LeanProofs.IPRA.Analysis.RationalMatrixScaling

open_ipra
open LeanProofs.IPRA.AnalyticNumberTheory.Primes (prime)
open LeanProofs.IPRA.Foundations.MasterCertificate (sequence entry subst_sequence sequence_decode)
open GaussianPolynomialDeterminantTerms (cell subst_cell)
open GaussianRationalSyntheticDivision (qmul_congr)
open GaussianScalarDiagonalDeterminant (diagonal subst_diagonalData diagonal_lookup weight_upper diagonal_det)
open RationalAlgebra (multiply_congr multiply_commutative multiply_associative)
open RationalArgmin (rationalEq subst_rationalEq)
open RationalArithmetic (multiply subst_multiply multiply_guard)
open RationalDeterminantPrimeIntegral (integral subst_integral integral_multiply)
open RationalDivision
  (reciprocal multiply_reciprocal_right multiply_reciprocal_left multiply_one_left rationalEq_of_eq
   rationalEq_refl rationalEq_symm rationalEq_trans rationalEq_recode rationalEq_multiply_congr)
open RationalGaussianEmbedding (scalarOne subst_scalarOne embed subst_embed embed_congr embed_multiply embed_eq_iff)
open RationalMatrixAlgebra
open RationalPrimeValuation (nonzero)
open RationalRowSpanGaussianEmbedding (matrix matrix_lookup)
open RationalScalarDeterminantGaussianEmbedding (determinant determinant_embedding)
open RationalScalarPowerGaussianEmbedding (power power_embedding)

variable {n : ℕ} {Γ : List (Fm PTm n)}

theorem wellFormedRect_scaleMat (s A M N : PTm n) :
    Γ ⊢[PRAAx] wellFormedRect (scaleMat s A M N) M N := by
  unfold wellFormedRect wellFormedRow
  ipra_enter [hi, hj] using [subst_cell, RationalNormalForm.subst_wellFormed, subst_scaleMat]
  exact wellFormed_congr (scaleMat_at _ _ _ _ _ _ hi hj) (multiply_guard _ _)

theorem scaleMat_congr_matEq {s t A B M N : PTm n}
    (hs : Γ ⊢[PRAAx] rationalEq s t) (hAB : Γ ⊢[PRAAx] matEq A B M N) :
    Γ ⊢[PRAAx] matEq (scaleMat s A M N) (scaleMat t B M N) M N := by
  unfold matEq matEqRow
  ipra_enter [hi, hj] with [hs, hAB] using [subst_cell, subst_rationalEq, subst_scaleMat, subst_matEq]
  refine rationalEq_of_lookups (scaleMat_at _ _ _ _ _ _ hi hj) (scaleMat_at _ _ _ _ _ _ hi hj) ?_
  exact rationalEq_multiply_congr hs (matEq_at hAB hi hj)

/-- Constant vector of length `m` whose entries equal `s`. -/
def constVec (s m : PTm n) : PTm n := sequence (var 1) m s

ipra_subst constVec [subst_sequence]

theorem constVec_at (s m i : PTm n) (hi : Γ ⊢[PRAAx] lt i m) :
    Γ ⊢[PRAAx] entry (constVec s m) i ≐ s :=
  sequence_decode (var 1) (x := s) hi

/-- Scalar `m × m` diagonal matrix `s · I_m`. -/
def scalarMat (s m : PTm n) : PTm n := diagMat m (constVec s m)

ipra_subst scalarMat

theorem scaleMat_eq_mul_left (s A M N : PTm n) :
    Γ ⊢[PRAAx] matEq (scaleMat s A M N) (matMul (scalarMat s M) A M M N) M N := by
  unfold matEq matEqRow
  ipra_enter [hi, hj] using [subst_cell, subst_rationalEq, subst_scaleMat, subst_matMul, subst_scalarMat]
  refine rationalEq_trans (rationalEq_of_eq ((scaleMat_at _ _ _ _ _ _ hi hj).eqTrans ?_))
    (rationalEq_symm (matMul_diag_left _ _ _ _ _ _ hi hj))
  exact multiply_congr (constVec_at _ _ _ hi).eqSymm (.eqRefl _)

theorem scaleMat_eq_mul_right (s A M N : PTm n) :
    Γ ⊢[PRAAx] matEq (scaleMat s A M N) (matMul A (scalarMat s N) M N N) M N := by
  unfold matEq matEqRow
  ipra_enter [hi, hj] using [subst_cell, subst_rationalEq, subst_scaleMat, subst_matMul, subst_scalarMat]
  refine rationalEq_trans (rationalEq_of_eq ((scaleMat_at _ _ _ _ _ _ hi hj).eqTrans ?_))
    (rationalEq_symm (matMul_diag_right _ _ _ _ _ _ hi hj))
  exact (multiply_commutative _ _).eqTrans (multiply_congr (.eqRefl _) (constVec_at _ _ _ hj).eqSymm)

theorem scaleMat_mul_left (s L A M K N : PTm n) :
    Γ ⊢[PRAAx] matEq (matMul L (scaleMat s A K N) M K N) (scaleMat s (matMul L A M K N) M N) M N :=
  ipra_chain matEq_trans [matMul_congr_right L M K N (scaleMat_eq_mul_right s A K N),
    matEq_symm (matMul_assoc L A (scalarMat s N) M K N N),
    matEq_symm (scaleMat_eq_mul_right s (matMul L A M K N) M N)]

theorem scaleMat_mul_right (s A R M K N : PTm n) :
    Γ ⊢[PRAAx] matEq (matMul (scaleMat s A M K) R M K N) (scaleMat s (matMul A R M K N) M N) M N :=
  ipra_chain matEq_trans [matMul_congr_left R M K N (scaleMat_eq_mul_left s A M K),
    matMul_assoc (scalarMat s M) A R M M K N,
    matEq_symm (scaleMat_eq_mul_left s (matMul A R M K N) M N)]

theorem scaleMat_scaleMat (s t A M N : PTm n) :
    Γ ⊢[PRAAx] matEq (scaleMat s (scaleMat t A M N) M N) (scaleMat (multiply s t) A M N) M N := by
  unfold matEq matEqRow
  ipra_enter [hi, hj] using [subst_cell, subst_rationalEq, subst_scaleMat, subst_multiply]
  refine rationalEq_of_eq ((scaleMat_at _ _ _ _ _ _ hi hj).eqTrans ?_)
  refine (multiply_congr (.eqRefl _) (scaleMat_at _ _ _ _ _ _ hi hj)).eqTrans ?_
  exact ((scaleMat_at _ _ _ _ _ _ hi hj).eqTrans (multiply_associative _ _ _)).eqSymm

theorem scaleMat_one (A M N : PTm n) :
    Γ ⊢[PRAAx] matEq (scaleMat scalarOne A M N) A M N := by
  unfold matEq matEqRow
  ipra_enter [hi, hj] using [subst_cell, subst_rationalEq, subst_scaleMat, subst_scalarOne]
  exact rationalEq_trans
    (rationalEq_of_eq ((scaleMat_at _ _ _ _ _ _ hi hj).eqTrans (multiply_one_left _)))
    (rationalEq_recode _)

/-- Cancel a scale factor using any left inverse at the level of rational values. -/
theorem scaleMat_cancel {c d A B m s : PTm n}
    (hcd : Γ ⊢[PRAAx] rationalEq (multiply c d) scalarOne)
    (eq : Γ ⊢[PRAAx] matEq A (scaleMat d B m s) m s) :
    Γ ⊢[PRAAx] matEq (scaleMat c A m s) B m s :=
  ipra_chain matEq_trans [scaleMat_congr_matEq (rationalEq_refl c) eq, scaleMat_scaleMat c d B m s,
    scaleMat_congr_matEq hcd (matEq_refl B m s), scaleMat_one B m s]

theorem scaleMat_reciprocal {c A B m s : PTm n} (hc : Γ ⊢[PRAAx] nonzero c)
    (eq : Γ ⊢[PRAAx] matEq A (scaleMat (reciprocal c) B m s) m s) :
    Γ ⊢[PRAAx] matEq (scaleMat c A m s) B m s :=
  scaleMat_cancel (rationalEq_of_eq (multiply_reciprocal_right c hc)) eq

theorem matEq_scaleMat_reciprocal {c A B m s : PTm n} (hc : Γ ⊢[PRAAx] nonzero c)
    (eq : Γ ⊢[PRAAx] matEq (scaleMat c A m s) B m s) :
    Γ ⊢[PRAAx] matEq A (scaleMat (reciprocal c) B m s) m s :=
  matEq_symm (scaleMat_cancel (rationalEq_of_eq (multiply_reciprocal_left c hc)) (matEq_symm eq))

theorem scaleMat_comm (s t A M N : PTm n) :
    Γ ⊢[PRAAx] matEq (scaleMat s (scaleMat t A M N) M N) (scaleMat t (scaleMat s A M N) M N) M N :=
  ipra_chain matEq_trans [scaleMat_scaleMat s t A M N,
    scaleMat_congr_matEq (rationalEq_of_eq (multiply_commutative s t)) (matEq_refl A M N),
    matEq_symm (scaleMat_scaleMat t s A M N)]

theorem integralRect_scaleMat (p s A M N : PTm n)
    (hp : Γ ⊢[PRAAx] prime p) (hs : Γ ⊢[PRAAx] integral p s)
    (hA : Γ ⊢[PRAAx] integralRect p A M N) :
    Γ ⊢[PRAAx] integralRect p (scaleMat s A M N) M N := by
  unfold integralRect integralRectRow
  ipra_enter [hi, hj] with [hp, hs, hA] using
    [subst_cell, subst_scaleMat, subst_integral, subst_integralRect, AnalyticNumberTheory.Fermat.subst_prime]
  exact integral_congr (.eqRefl _) (scaleMat_at _ _ _ _ _ _ hi hj).eqSymm
    (integral_multiply _ _ _ hp hs (integralRect_at hA hi hj))

/-- Read the weighted entry directly, without a denominator assumption on q. -/
theorem integral_scale_at {p q X h k i j : PTm n}
    (hint : Γ ⊢[PRAAx] integralRect p (scaleMat q X h k) h k)
    (hi : Γ ⊢[PRAAx] lt i h) (hj : Γ ⊢[PRAAx] lt j k) :
    Γ ⊢[PRAAx] integral p (multiply q (cell X i j)) :=
  integral_congr (.eqRefl _) (scaleMat_at _ _ _ _ _ _ hi hj) (integralRect_at hint hi hj)

/-- Lifting a rational scalar matrix gives the Gaussian diagonal as a table code. -/
theorem matrix_scalarMat (s m : PTm n) :
    Γ ⊢[PRAAx] matrix (scalarMat s m) m m ≐ diagonal (embed s) m m := by
  have h := matEq_trans (Γ := Γ) (scaleMat_eq_mul_left s (identityMat m) m m) (matMul_id_right _ _ _)
  refine ((matrix_eq_iff _ _ _ _).iffMpr h).eqSymm.eqTrans ?_
  ipra_table_ext [hi, hj] using [LeanProofs.IPRA.Foundations.Table.subst_table, subst_scaleMat,
    subst_identityMat, subst_diagonalData, subst_embed]
  refine (matrix_lookup _ _ _ _ _ hi hj).eqTrans ?_
  refine (embed_congr ((scaleMat_at _ _ _ _ _ _ hi hj).eqTrans (multiply_commutative _ _))).eqTrans ?_
  refine (embed_multiply _ _).eqTrans ?_
  exact (qmul_congr (embed_identity_entry hi hj) (weight_upper _ _ _ hi).eqSymm).eqTrans
    (diagonal_lookup _ _ _ _ _ hi hj).eqSymm

theorem determinant_scalarMat (s m : PTm n) :
    Γ ⊢[PRAAx] rationalEq (determinant (scalarMat s m) m) (power s m) := by
  refine (embed_eq_iff _ _).iffMp ((determinant_embedding (scalarMat s m) m).eqTrans ?_)
  ipra_rw [matrix_scalarMat s m] using [GaussianScalarDeterminant.subst_scalarDet]
  exact (diagonal_det _ _ _ (le_refl m)).eqTrans (power_embedding s m).eqSymm

theorem determinant_scaleMat (s A m : PTm n) :
    Γ ⊢[PRAAx] rationalEq (determinant (scaleMat s A m m) m)
      (multiply (power s m) (determinant A m)) :=
  ipra_chain rationalEq_trans [determinant_congr_matEq _ _ _ (scaleMat_eq_mul_left s A m m),
    determinant_matMul (scalarMat s m) A m,
    rationalEq_multiply_congr (determinant_scalarMat s m) (rationalEq_refl (determinant A m))]

#print axioms integral_scale_at
#print axioms matrix_scalarMat
#print axioms scaleMat_reciprocal
#print axioms matEq_scaleMat_reciprocal
#print axioms scaleMat_comm
#print axioms scaleMat_eq_mul_left
#print axioms determinant_scaleMat

end LeanProofs.IPRA.Analysis.RationalMatrixScaling

namespace LeanProofs.IPRA.Analysis.RationalLocalInversion

export LeanProofs.IPRA.Analysis.RationalMatrixScaling
  (scaleMat subst_scaleMat scaleMat_at wellFormedRect_scaleMat scaleMat_congr_matEq
   constVec subst_constVec constVec_at scalarMat subst_scalarMat scaleMat_eq_mul_left
   scaleMat_eq_mul_right scaleMat_mul_left scaleMat_mul_right scaleMat_scaleMat scaleMat_one
   scaleMat_cancel scaleMat_reciprocal matEq_scaleMat_reciprocal scaleMat_comm integralRect_scaleMat
   integral_scale_at determinant_scalarMat determinant_scaleMat)

end LeanProofs.IPRA.Analysis.RationalLocalInversion
