import IPRADerivations.Algebra.FiniteSeries.Indeterminate
import IPRADerivations.Algebra.FiniteSeries.RescaleProduct
import IPRADerivations.Algebra.FiniteSeries.RootPowerOffset
import IPRADerivations.Foundations.BlockComplement

/-! # Splitting powers of a root into complete blocks and a remainder

For X^D = p U and UV = 1 the power in degree d = D t + r is
p^t times X^r U^t. Multiplication by the complementary factor
X^((D-1)d) V^d then gives p^(d-t) times the unit on X^r U^t.
Neither identity requires cancellation of p. -/

set_option autoImplicit false
set_option maxHeartbeats 1500000
set_option maxRecDepth 7400

namespace LeanProofs.IPRA.Algebra.FiniteSeries

open_ipra
open Coefficients
open LeanProofs.IPRA.Foundations.BlockComplement

variable [Coefficients] {n : ℕ} {Γ : List (Fm PTm n)}

theorem unit_pair_power (q F R S U V t : PTm n)
    (hq : Γ ⊢[PRAAx] le two q) (hF : Γ ⊢[PRAAx] le one F) (hR : Γ ⊢[PRAAx] lt R (pw q F))
    (inv : Γ ⊢[PRAAx] coeffMul q F R S U V ≐ coeffUnit q F R S) :
    let P := coeffPower q F R S
    Γ ⊢[PRAAx] coeffMul q F R S (P U t) (P V t) ≐ coeffUnit q F R S :=
  (coeff_power_product q F R S U V t hq hF hR).eqSymm.eqTrans
    ((coeff_power_congr _ _ _ _ inv (.eqRefl _)).eqTrans (coeff_unit_power _ _ _ _ _ hq hF hR))

theorem unit_remainder (q F R S U V d t : PTm n)
    (hq : Γ ⊢[PRAAx] le two q) (hF : Γ ⊢[PRAAx] le one F) (hR : Γ ⊢[PRAAx] lt R (pw q F))
    (inv : Γ ⊢[PRAAx] coeffMul q F R S U V ≐ coeffUnit q F R S)
    (ht : Γ ⊢[PRAAx] le t d) :
    let P := coeffPower q F R S
    Γ ⊢[PRAAx] coeffMul q F R S (P V d) (P U t) ≐ P V (monus d t) := by
  intro P
  have pair := unit_pair_power q F R S U V t hq hF hR inv
  have split := (coeff_power_congr q F R S (.eqRefl V) (eq_add_of_le ht)).eqTrans
    (coeff_power_add _ _ _ _ _ _ _ hq hF hR)
  refine (coeff_mul_comm q F R S _ _ (le_trans Common.one_le_two hq) hF).eqTrans ?_
  refine (mul_pair_congr _ _ _ _ (.eqRefl _) split).eqTrans ?_
  refine (coeff_mul_assoc q F R S _ _ _ hq hF hR).eqSymm.eqTrans ?_
  exact (mul_pair_congr _ _ _ _ pair (.eqRefl _)).eqTrans (coeff_power_unit _ _ _ _ _ _ hq hF hR)

def degreeFactor (q F R S X V D d : PTm n) :=
  coeffMul q F R S (coeffPower q F R S X (monus D one * d)) (coeffPower q F R S V d)
omit [Coefficients] in
ipra_subst degreeFactor [subst_coeffMul,subst_coeffPower]

def parameterPart (q F R S X U t r : PTm n) :=
  coeffMul q F R S (coeffPower q F R S X r) (coeffPower q F R S U t)
omit [Coefficients] in
ipra_subst parameterPart [subst_coeffMul,subst_coeffPower]

theorem coeff_power_split (q F R S p D d X U t r : PTm n)
    (hq : Γ ⊢[PRAAx] le two q) (hF : Γ ⊢[PRAAx] le one F) (hR : Γ ⊢[PRAAx] lt R (pw q F))
    (split : Γ ⊢[PRAAx] d ≐ D*t+r)
    (root : Γ ⊢[PRAAx] coeffPower q F R S X D ≐ coeffScale q F p U) :
    Γ ⊢[PRAAx] coeffPower q F R S X d ≐ coeffScale q F (pw p t) (parameterPart q F R S X U t r) := by
  have e : Γ ⊢[PRAAx] d ≐ r+t*D := split.eqTrans (by ipra_ring)
  refine (coeff_power_congr _ _ _ _ (.eqRefl _) e).eqTrans ?_
  exact (coeff_root_power_offset _ _ _ _ _ _ _ _ _ _ hq hF hR root).eqTrans
    (coeff_scalar_left _ _ _ _ _ _ _ (le_trans Common.one_le_two hq))

theorem degree_factor_split (q F R S p D d X U V t r : PTm n)
    (hq : Γ ⊢[PRAAx] le two q) (hF : Γ ⊢[PRAAx] le one F) (hR : Γ ⊢[PRAAx] lt R (pw q F))
    (hD : Γ ⊢[PRAAx] le one D) (split : Γ ⊢[PRAAx] d ≐ D*t+r)
    (root : Γ ⊢[PRAAx] coeffPower q F R S X D ≐ coeffScale q F p U)
    (inv : Γ ⊢[PRAAx] coeffMul q F R S U V ≐ coeffUnit q F R S) :
    Γ ⊢[PRAAx] coeffMul q F R S (degreeFactor q F R S X V D d) (parameterPart q F R S X U t r) ≐
      coeffScale q F (pw p (monus d t)) (coeffUnit q F R S) := by
  have parts := block_complement D d t r hD split
  have powers := (coeff_power_add q F R S X (monus D one*d) r hq hF hR).eqSymm.eqTrans
    ((coeff_power_congr _ _ _ _ (.eqRefl _) parts.andE₂).eqTrans
      ((coeff_power_congr _ _ _ _ (.eqRefl _) (mul_comm _ _)).eqTrans
        (coeff_root_power q F R S p D U X _ hq hF hR root)))
  refine (coeff_mul_interchange q F R S _ _ _ _ hq hF hR).eqTrans ?_
  refine (mul_pair_congr _ _ _ _ powers (unit_remainder _ _ _ _ _ _ _ _ hq hF hR inv parts.andE₁)).eqTrans ?_
  refine (coeff_scalar_left _ _ _ _ _ _ _ (le_trans Common.one_le_two hq)).eqTrans ?_
  exact scalar_right_congr _ _ _ (unit_pair_power _ _ _ _ _ _ _ hq hF hR inv)

#print axioms unit_pair_power
#print axioms unit_remainder
#print axioms coeff_power_split
#print axioms degree_factor_split

end LeanProofs.IPRA.Algebra.FiniteSeries
