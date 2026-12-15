import IPRADerivations.Algebra.FiniteSeries.RationalRootSeries
import IPRADerivations.Algebra.FiniteSeries.ScaleProduct
import IPRADerivations.Analysis.RationalArithmetic.PrimeDivisibility.ResidueProducts

/-! # Multiplicativity of scaled rational coefficients

The input exponents add. The chosen precision can be unrelated
to either exponent or their sum. -/

set_option autoImplicit false
set_option maxHeartbeats 1350000

namespace LeanProofs.IPRA.Algebra.FiniteSeries

open_ipra
open Coefficients
open LeanProofs.IPRA.AnalyticNumberTheory.Primes (prime)
open LeanProofs.IPRA.Analysis.RationalArithmetic (multiply)
open LeanProofs.IPRA.Analysis.GaussianRationalSyntheticBounds (natCode)
open LeanProofs.IPRA.Analysis.RationalDeterminantPrimeIntegral (integral)
open LeanProofs.IPRA.Analysis.RationalPrimeDivisibility (cleared_residue_product)

variable [Coefficients] [ModularCoefficients] {n : ℕ} {Γ : List (Fm PTm n)}

theorem scaled_rational_product (p k F R S X i j x y : PTm n)
    (hp : Γ ⊢[PRAAx] prime p) (hq : Γ ⊢[PRAAx] le two (pw p k)) (hF : Γ ⊢[PRAAx] le one F)
    (hR : Γ ⊢[PRAAx] lt R (pw (pw p k) F))
    (hx : Γ ⊢[PRAAx] integral p (multiply (natCode (pw p i)) x))
    (hy : Γ ⊢[PRAAx] integral p (multiply (natCode (pw p j)) y)) :
    let A := scaledRationalAt p k F R S X
    Γ ⊢[PRAAx] integral p (multiply (natCode (pw p (i+j))) (multiply x y)) ⋏
      coeffMul (pw p k) F R S (A i x) (A j y) ≐ A (i+j) (multiply x y) := by
  have pos := le_trans Common.one_le_two hq
  have eq := cleared_residue_product p k i j x y hp hx hy
  refine .andI eq.andE₁ ((coeff_scale_product _ _ _ _ _ _ _ _ pos hF).eqTrans ?_)
  refine (coeff_scale_residue _ _ _ _ _ pos eq.andE₂).eqTrans ?_
  exact scalar_right_congr _ _ _ (coeff_power_add _ _ _ _ _ _ _ hq hF hR).eqSymm

#print axioms scaled_rational_product

end LeanProofs.IPRA.Algebra.FiniteSeries
