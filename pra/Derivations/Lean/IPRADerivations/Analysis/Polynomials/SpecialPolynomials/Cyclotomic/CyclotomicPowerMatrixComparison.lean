import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalQuadraticProjection
import IPRADerivations.Analysis.Polynomials.SpecialPolynomials.Cyclotomic.CyclotomicBasePowers
import IPRADerivations.Analysis.Polynomials.SpecialPolynomials.Cyclotomic.CyclotomicBasisInput

/-! # Comparing the signed and rational cyclotomic power matrices

The two multiplication tables use the same monic action. Its companion
orbit reads the power at k+j even when this sum reaches the conductor.
The comparison therefore needs only positivity of the conductor. -/

set_option autoImplicit false
set_option maxRecDepth 26000
set_option maxHeartbeats 1300000

namespace LeanProofs.IPRA.Analysis.CyclotomicPowerMatrix

open_ipra
open LeanProofs.IPRA.AnalyticNumberTheory.Order (phi_positive)
open LeanProofs.IPRA.AnalyticNumberTheory.Totient (phi)
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry)
open CyclotomicPowerColumn (baseTable subst_baseTable base_operator op basis modulus_data)
open GaussianPolynomialDeterminantTerms (cell subst_cell)
open RationalQuadratic (projection projection_at subst_projection)
open GaussianSignedAction (code)
open RationalArgmin (rationalEq subst_rationalEq)
open RationalGaussianEmbedding (embed embed_congr embed_equal rational_equal_of_embed)
open RationalIntegerNormalization (normalize)
open RationalMatrixAlgebra (matEq matEqRow matEq_at rationalEq_of_lookups)
open RationalPowerColumn (operator_lift)
open RationalRowSpanGaussianEmbedding (matrix_lookup)
open RationalSignedInteger (normalize_one normalize_one_congr)

variable {n : ℕ} {Γ : List (Fm PTm n)} {P k i j : PTm n}

/-- Multiplication by the k-th basis element has integral entries.
The entry at (i,j) is the coefficient of X^i in X^(k+j). -/
theorem base_coefficient_code (hP : Γ ⊢[PRAAx] le one P)
    (hk : Γ ⊢[PRAAx] lt k (phi P)) (hi : Γ ⊢[PRAAx] lt i (phi P))
    (hj : Γ ⊢[PRAAx] lt j (phi P)) :
    Γ ⊢[PRAAx] embed (cell (entry (baseTable P) k) i j) ≐ code (coefficient P i (k+j)) := by
  let m := phi P
  let G := basis m k
  have act := operator_lift _ G m (phi_positive hP) (modulus_data hP).andE₂
  exact ipra_chain Prf.eqTrans [
    embed_equal _ _ (matEq_at (base_operator hP hk) hi hj),
    (matrix_lookup (op P G) m m i j hi hj).eqSymm,
    RationalSquareComposition.get act hi hj,
    CyclotomicFrame.power_code P i k j hP hi hk hj]

/-- The quadratic entry is a scalar, with the rational value of the basis entry. -/
theorem power_matrix_base_at (hP : Γ ⊢[PRAAx] le one P)
    (hk : Γ ⊢[PRAAx] lt k (phi P)) (hi : Γ ⊢[PRAAx] lt i (phi P))
    (hj : Γ ⊢[PRAAx] lt j (phi P)) :
    let v := powerMatrix.cell i j (pairT k P)
    Γ ⊢[PRAAx] rationalEq (normalize v.re one) (cell (entry (baseTable P) k) i j) ⋏
      ZT.eq v.im (ZT.ofNat zero) := by
  intro v
  have c := power_matrix_at (Γ := Γ) P k i j
  refine .andI (rational_equal_of_embed _ _ ?_) c.andE₂
  exact (embed_congr ((normalize_one_congr c.andE₁).eqTrans (normalize_one _))).eqTrans
    (base_coefficient_code hP hk hi hj).eqSymm

/-- Read the scalar component of the signed power matrix as a rational matrix. -/
def rationalPowerMatrix (P k : PTm n) :=
  projection powerMatrix (phi P) (phi P) (pairT k P)

ipra_subst rationalPowerMatrix [subst_projection,phi,subst_pairT]

theorem rational_power_matrix_at (k : PTm n) (hi : Γ ⊢[PRAAx] lt i (phi P))
    (hj : Γ ⊢[PRAAx] lt j (phi P)) :
    Γ ⊢[PRAAx] cell (rationalPowerMatrix P k) i j ≐
      normalize (powerMatrix.cell i j (pairT k P)).re one :=
  projection_at powerMatrix (pairT k P) hi hj

theorem power_matrix_base (hP : Γ ⊢[PRAAx] le one P) (hk : Γ ⊢[PRAAx] lt k (phi P)) :
    Γ ⊢[PRAAx] matEq (rationalPowerMatrix P k) (entry (baseTable P) k) (phi P) (phi P) := by
  unfold matEq matEqRow
  ipra_enter [hi,hj] with [hP,hk] using [subst_rationalEq,subst_cell,subst_rationalPowerMatrix,
    subst_entry,subst_baseTable,phi]
  exact rationalEq_of_lookups (rational_power_matrix_at _ hi hj) (.eqRefl _)
    (power_matrix_base_at hP hk hi hj).andE₁

#print axioms base_coefficient_code
#print axioms power_matrix_base_at
#print axioms subst_rationalPowerMatrix
#print axioms rational_power_matrix_at
#print axioms power_matrix_base

end LeanProofs.IPRA.Analysis.CyclotomicPowerMatrix
