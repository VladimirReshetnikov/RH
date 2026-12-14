import IPRADerivations.Algebra.DividedPowers.GaussianParity
import IPRADerivations.Algebra.FiniteSeries.ScalarNilpotence

/-! # Converting Gaussian rows to powers of a quadratic coefficient

If −e = 2u, the ordinary quadratic coefficient after clearing at p
is p u. The congruence of the scalar weights accounts for both the
odd product in the raw row and the factor 2^j extracted from (−e)^j. -/

set_option autoImplicit false
set_option maxHeartbeats 950000
set_option maxRecDepth 7400

namespace LeanProofs.IPRA.Algebra.DividedPowers.TableRing

open_ipra
open LeanProofs.IPRA.Algebra.FiniteSeries
open Coefficients

variable [Coefficients] {n : ℕ} {Γ : List (Fm PTm n)}

theorem gaussian_weighted_odd (q F R S j w e : PTm n) :
    Γ ⊢[PRAAx] coeffScale q F w (gaussianRow q F R S e (succ (j+j))) ≐ coeffZero q F :=
  (scalar_right_congr _ _ _ (gaussian_row_odd _ _ _ _ _ _)).eqTrans (scalar_zero_vec _ _ _)

theorem gaussian_weighted_even [ModularCoefficients] (q F R S p j w v e u : PTm n)
    (hq : Γ ⊢[PRAAx] le two q) (hF : Γ ⊢[PRAAx] le one F) (hR : Γ ⊢[PRAAx] lt R (pw q F))
    (hw : Γ ⊢[PRAAx] rem (w * (ap2 (prodF (succ (var 0 + var 0))) j zero * pw two j)) q ≐
      rem (v * pw p j) q)
    (he : Γ ⊢[PRAAx] coeffScale q F (pred q) e ≐ coeffScale q F two u) :
    Γ ⊢[PRAAx] coeffScale q F w (gaussianRow q F R S e (j+j)) ≐
      coeffScale q F v (coeffPower q F R S (coeffScale q F p u) j) := by
  have pos := le_trans Common.one_le_two hq
  ipra_rw [gaussian_row_even _ _ _ _ _ _ hq hF hR,he,
    coeff_power_scaled _ _ _ _ two _ _ hq hF hR,coeff_power_scaled _ _ _ _ p _ _ hq hF hR,
    scale_mul _ _ _ (pw two j) _ pos,scale_mul _ _ w _ _ pos,scale_mul _ _ v _ _ pos]
    using [subst_coeffScale,subst_coeffPower]
  refine (coeff_scale_rem _ _ _ _ pos).eqTrans (Prf.eqTrans ?_ (coeff_scale_rem _ _ _ _ pos).eqSymm)
  ipra_rw [hw] using [subst_coeffScale]

#print axioms gaussian_weighted_odd
#print axioms gaussian_weighted_even

end LeanProofs.IPRA.Algebra.DividedPowers.TableRing
