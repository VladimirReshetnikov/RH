import IPRADerivations.Algebra.FiniteSeries.ScalarPowerMap
import IPRADerivations.Analysis.Polynomials.SpecialPolynomials.Cyclotomic.QuadraticEvaluation

/-! # Transport of quadratic evaluations at fixed precision

At the same modulus both evaluations read identical scalar residues.
The two generators can therefore be transported through a coefficient
map without any conditions on the stored rows. -/

set_option autoImplicit false
set_option maxHeartbeats 350000
set_option maxRecDepth 8500

namespace LeanProofs.IPRA.Analysis.RationalMonicAction

open_ipra
open LeanProofs.IPRA.Algebra.FiniteSeries
open LeanProofs.IPRA.Algebra.FiniteSeries.Coefficients

variable [Coefficients] [ModularCoefficients] [UnitalCoefficients]
  {n : ℕ} {Γ : List (Fm PTm n)} {φ : PTm 2}
  {q F R S F' R' S' x : PTm n}

theorem coeff_map_row_value (W m G : PTm n)
    (hq : Γ ⊢[PRAAx] le two q) (hF : Γ ⊢[PRAAx] le one F) (hR : Γ ⊢[PRAAx] lt R (pw q F))
    (hF' : Γ ⊢[PRAAx] le one F') (hR' : Γ ⊢[PRAAx] lt R' (pw q F'))
    (hom : Γ ⊢[PRAAx] coeffHom φ q F R S q F' R' S' x) :
    Γ ⊢[PRAAx] inst2 φ (rowValue q F R S W m G) x ≐
      rowValue q F' R' S' (inst2 φ W x) m G :=
  coeff_map_scalar_power_sum rowCoefficient W m (pairT q (pairT m G)) hq hF hR hq hF' hR' hom

theorem coeff_map_quadratic_value (W B m G H : PTm n)
    (hq : Γ ⊢[PRAAx] le two q) (hF : Γ ⊢[PRAAx] le one F) (hR : Γ ⊢[PRAAx] lt R (pw q F))
    (hF' : Γ ⊢[PRAAx] le one F') (hR' : Γ ⊢[PRAAx] lt R' (pw q F'))
    (hom : Γ ⊢[PRAAx] coeffHom φ q F R S q F' R' S' x) :
    Γ ⊢[PRAAx] inst2 φ (quadraticValue q F R S W B m G H) x ≐
      quadraticValue q F' R' S' (inst2 φ W x) (inst2 φ B x) m G H := by
  unfold quadraticValue
  refine (coeff_map_add φ q F R S q F' R' S' x _ _ hom).eqTrans
    (sum_congr _ _ (coeff_map_row_value W m G hq hF hR hF' hR' hom) ?_)
  exact (coeff_map_mul φ q F R S q F' R' S' x B _ hom).eqTrans
    (mul_pair_congr _ _ _ _ (.eqRefl _) (coeff_map_row_value W m H hq hF hR hF' hR' hom))

#print axioms coeff_map_row_value
#print axioms coeff_map_quadratic_value

end LeanProofs.IPRA.Analysis.RationalMonicAction
