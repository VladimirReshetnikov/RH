import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalQuadraticScalarGrid
import IPRADerivations.Analysis.Polynomials.SpecialPolynomials.Cyclotomic.CyclotomicInverseColumn

/-! # Cyclotomic powers acting on paired quadratic coordinates

Both the multiplication matrices and the inverse-column matrix
have scalar entries. Adjoining the quadratic basis doubles each
coordinate in place. -/

set_option autoImplicit false
set_option maxHeartbeats 1400000
set_option maxRecDepth 26000

namespace LeanProofs.IPRA.Analysis.CyclotomicPowerMatrix

open_ipra
open LeanProofs.IPRA.AnalyticNumberTheory.Totient (phi)
open LeanProofs.IPRA.Foundations.MasterCertificate (entry)
open CyclotomicPowerColumn (baseTable)
open RationalDivision (rationalEq_of_eq)
open RationalKroneckerProduct (matKron subst_matKron matKron_congr_matEq)
open RationalMatrixAlgebra (identityMat subst_identityMat matEq_refl)
open RationalQuadratic (actionGrid actionRow subst_actionEntry scalar_action_at action_grid_congr)

variable {n : ℕ} {Γ : List (Fm PTm n)} {P k : PTm n}

theorem power_matrix_grid (a b : ZT n) (P k : PTm n) :
    Γ ⊢[PRAAx] actionGrid powerMatrix a b
      (matKron (rationalPowerMatrix P k) (identityMat two) (phi P) (phi P) two two)
      (pairT k P) (phi P) (phi P) := by
  unfold actionGrid actionRow
  ipra_enter [hi,hj] using [subst_actionEntry,subst_matKron,subst_identityMat,
    subst_rationalPowerMatrix,subst_pairT,phi]
  ipra_scope [i,j] _ _ shifting [P,k]
  exact scalar_action_at powerMatrix _ _ _ _ hi hj
    (rationalEq_of_eq (rational_power_matrix_at k' hi hj).eqSymm)
    (power_matrix_at P' k' i j).andE₂

theorem base_matrix_grid (a b : ZT n) (hP : Γ ⊢[PRAAx] le one P)
    (hk : Γ ⊢[PRAAx] lt k (phi P)) :
    Γ ⊢[PRAAx] actionGrid powerMatrix a b
      (matKron (entry (baseTable P) k) (identityMat two) (phi P) (phi P) two two)
      (pairT k P) (phi P) (phi P) :=
  action_grid_congr (power_matrix_grid a b P k)
    (matKron_congr_matEq (power_matrix_base hP hk) (matEq_refl (identityMat two) two two))

theorem inverse_powers_grid (a b : ZT n) (P : PTm n) :
    Γ ⊢[PRAAx] actionGrid inversePowers a b
      (matKron (rationalInversePowers P) (identityMat two) (phi P) (phi P) two two)
      P (phi P) (phi P) := by
  unfold actionGrid actionRow
  ipra_enter [hi,hj] using [subst_actionEntry,subst_matKron,subst_identityMat,
    subst_rationalInversePowers,phi]
  ipra_scope [i,j] _ _ shifting [P]
  exact scalar_action_at inversePowers _ _ _ _ hi hj
    (rationalEq_of_eq (rational_inverse_powers_at hi hj).eqSymm)
    (inverse_powers_at P' i j).andE₂

#print axioms power_matrix_grid
#print axioms base_matrix_grid
#print axioms inverse_powers_grid

end LeanProofs.IPRA.Analysis.CyclotomicPowerMatrix
