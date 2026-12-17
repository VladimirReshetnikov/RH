import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalIndependentColumns
import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalIdentityMetric

/-! # Integrality of the images of selected basis columns

Check the image of each input column separately. The same prime then
works for the entire product and for the basis extracted from the list. -/

set_option autoImplicit false
set_option maxHeartbeats 800000
set_option maxRecDepth 12000

namespace LeanProofs.IPRA.Analysis.RationalIndependentColumns

open_ipra
open LeanProofs.IPRA.AnalyticNumberTheory.Primes (prime)
open LeanProofs.IPRA.AnalyticNumberTheory.Fermat (subst_prime)
open GaussianPolynomialDeterminantTerms (subst_cell)
open RationalDeterminantPrimeIntegral (subst_integral)
open RationalMatrixAlgebra
open RationalOrthogonalBasis (absorbBasis colVec subst_colVec subMat_full)
open private product_column from IPRADerivations.Analysis.LinearAlgebra.Local.RationalSelectedColumns

variable {n : ℕ} {Γ : List (Fm PTm n)} {ℓ A W L m k j : PTm n}

def integralColumns (ℓ A W L m k : PTm n) : Fm PTm n :=
  .all (lt (var 0) (Syn.shift k) ⟶ integralRect (Syn.shift ℓ)
    (matMul (Syn.shift A) (colVec (Syn.shift W) (Syn.shift m) (var 0))
      (Syn.shift L) (Syn.shift m) one) (Syn.shift L) one)

ipra_subst integralColumns [subst_integralRect,subst_matMul,subst_colVec,Syn.subst_shift,Syn.shift_subst]

theorem integral_column_at (hi : Γ ⊢[PRAAx] integralColumns ℓ A W L m k)
    (hj : Γ ⊢[PRAAx] lt j k) :
    Γ ⊢[PRAAx] integralRect ℓ (matMul A (colVec W m j) L m one) L one := by
  ipra_elim hi at j with [hj] using [integralColumns,subst_integralRect,subst_matMul,subst_colVec]

theorem integral_of_columns (hp : Γ ⊢[PRAAx] prime ℓ)
    (hi : Γ ⊢[PRAAx] integralColumns ℓ A W L m k) :
    Γ ⊢[PRAAx] integralRect ℓ (matMul A W L m k) L k := by
  unfold integralRect integralRectRow
  ipra_enter [hr,hj] with [hp,hi] using
    [subst_prime,subst_integralColumns,subst_matMul,subst_integral,subst_cell]
  exact integral_of_rationalEq hp (wellFormedRect_at (wellFormedRect_matMul _ _ _ _ _) hr hj)
    (product_column _ _ _ _ _ _ _ hr hj)
    (integralRect_at (integral_column_at hi hj) hr (le_refl one))

theorem integral_basis (hp : Γ ⊢[PRAAx] prime ℓ)
    (hi : Γ ⊢[PRAAx] integralColumns ℓ A W L m k) :
    let G := identityMat m
    let r := selectedRank G W m k
    let B := absorbBasis G zero W m zero k
    Γ ⊢[PRAAx] integralRect ℓ (matMul A B L m r) L r := by
  intro G r B
  have selected := independent_integral_columns ℓ A L G W m k r hp
    (RationalIdentityMetric.sym m) (RationalIdentityMetric.pivots m) (le_refl r)
    (integral_of_columns hp hi)
  exact integralRect_congr_matEq _ _ _ _ _ hp (wellFormedRect_matMul _ _ _ _ _)
    (matMul_congr_right A L m r (matEq_symm (subMat_full B m r))) selected

#print axioms integral_of_columns
#print axioms integral_basis

end LeanProofs.IPRA.Analysis.RationalIndependentColumns
