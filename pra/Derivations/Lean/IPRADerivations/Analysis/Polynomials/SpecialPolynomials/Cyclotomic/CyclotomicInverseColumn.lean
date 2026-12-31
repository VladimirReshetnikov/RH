import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalNaturalProduct
import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalQuadraticProjection
import IPRADerivations.Analysis.Polynomials.SpecialPolynomials.Cyclotomic.CyclotomicInversePower
import IPRADerivations.Analysis.Polynomials.SpecialPolynomials.Cyclotomic.CyclotomicPowerMatrixComparison

/-! # Inverse columns in the rational cyclotomic power basis

The signed product identity at the quadratic parameters a = b = 0
directly gives an identity over the rationals. This also covers
column zero, whose stored exponent is the conductor itself. -/

set_option autoImplicit false
set_option maxRecDepth 26000
set_option maxHeartbeats 1500000

namespace LeanProofs.IPRA.Analysis.CyclotomicPowerMatrix

open_ipra
open LeanProofs.IPRA.AnalyticNumberTheory.Order (phi_positive)
open LeanProofs.IPRA.AnalyticNumberTheory.Totient (phi)
open LeanProofs.IPRA.Foundations.MasterCertificate (entry)
open CyclotomicPowerColumn (baseTable)
open GaussianPolynomialDeterminantTerms (cell subst_cell)
open GaussianSignedScalar (signed_congr)
open RationalArgmin (rationalEq rationalEq_congr subst_rationalEq)
open RationalGaussianEmbedding (embed_congr rational_equal_of_embed)
open RationalIntegerNormalization (normalize)
open RationalMatrixAlgebra
open RationalQuadratic (projection subst_projection projection_at projection_product)
open RationalSignedInteger (normalize_one)
open RationalStarAlgebraTraceForm (stdCol matMul_stdCol colOfMat_at subst_colOfMat)

variable {n : ℕ} {Γ : List (Fm PTm n)} {P k i : PTm n}

def rationalInversePowers (P : PTm n) := projection inversePowers (phi P) (phi P) P

ipra_subst rationalInversePowers [subst_projection,phi]

theorem rational_inverse_powers_at (hi : Γ ⊢[PRAAx] lt i (phi P))
    (hk : Γ ⊢[PRAAx] lt k (phi P)) :
    Γ ⊢[PRAAx] cell (rationalInversePowers P) i k ≐ normalize (inversePowers.cell i k P).re one :=
  projection_at inversePowers P hi hk

private theorem inverse_entry (hP : Γ ⊢[PRAAx] le one P)
    (hk : Γ ⊢[PRAAx] lt k (phi P)) (hi : Γ ⊢[PRAAx] lt i (phi P)) :
    Γ ⊢[PRAAx] rationalEq
      (cell (matMul (rationalPowerMatrix P k) (rationalInversePowers P) (phi P) (phi P) (phi P)) i k)
      (cell (identityMat (phi P)) i zero) := by
  have hz : Γ ⊢[PRAAx] lt zero (phi P) := phi_positive hP
  have v := inverse_product (ZT.ofNat zero) (ZT.ofNat zero) P i k hP hi hk
  apply rational_equal_of_embed
  exact (projection_product powerMatrix inversePowers (ZT.ofNat zero) (phi P) (pairT k P) P hi hk).eqTrans
    ((signed_congr v.andE₁).eqTrans
      (embed_congr ((identityMat_eqb hi hz).eqTrans (normalize_one _))).eqSymm)

/-- Multiplication by X^k sends the k-th inverse column to the unit. -/
theorem inverse_basis_column (hP : Γ ⊢[PRAAx] le one P) (hk : Γ ⊢[PRAAx] lt k (phi P)) :
    let m := phi P
    Γ ⊢[PRAAx] matEq (matMul (entry (baseTable P) k)
      (matMul (rationalInversePowers P) (stdCol m k) m m one) m m one) (stdCol m zero) m one := by
  intro m
  refine matEq_trans (matMul_congr_left _ _ _ _ (matEq_symm (power_matrix_base hP hk)))
    (matEq_trans (matEq_symm (matMul_assoc _ _ _ _ _ _ _))
      (matEq_trans (matMul_stdCol _ m m k hk) ?_))
  unfold stdCol matEq matEqRow
  ipra_enter [hi,hz] with [hP,hk] using [m,subst_rationalEq,subst_cell,subst_colOfMat,
    subst_identityMat,subst_matMul,subst_rationalPowerMatrix,subst_rationalInversePowers,phi]
  ipra_rw [Order.eq_zero_of_lt_one hz] using [subst_rationalEq,subst_cell]
  exact rationalEq_congr (colOfMat_at _ _ _ _ hi).eqSymm (colOfMat_at _ _ _ _ hi).eqSymm
    (inverse_entry hP hk hi)

#print axioms subst_rationalInversePowers
#print axioms rational_inverse_powers_at
#print axioms inverse_basis_column

end LeanProofs.IPRA.Analysis.CyclotomicPowerMatrix
