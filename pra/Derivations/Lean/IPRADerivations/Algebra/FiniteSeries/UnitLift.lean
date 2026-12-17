import IPRADerivations.Algebra.FiniteSeries.GeometricInverse
import IPRADerivations.Algebra.FiniteSeries.SumNormalization
import IPRADerivations.Algebra.FiniteSeries.CoefficientSubtraction
import IPRADerivations.Algebra.FiniteSeries.MonicUnitAction
import IPRADerivations.Algebra.FiniteSeries.ScalarJetPower
import IPRADerivations.Algebra.FiniteSeries.ScalarNilpotence

/-! # Inverting an element that is a unit up to a nilpotent defect

`unit_lift`: in a monic packet, if `c · w = 1 − n` and `n^t = 0`, then

  `c · (w · (1 + n + ⋯ + n^(t−1))) = 1`.

So an element that is invertible modulo a nilpotent ideal is invertible, with
an explicit inverse (`geometric`, the geometric sum of `GeometricInverse`).

`defect_of_difference` turns the statement `1 − c·w = n` into the hypothesis
`c·w = 1 − n` of `unit_lift`.

`scaled_nilpotent`: `(p · h)^k = 0` when `q ∣ p^k`; with it `unit_lift_scaled`
inverts an element that is a unit modulo `p`. -/

set_option autoImplicit false
set_option maxHeartbeats 1600000
set_option maxRecDepth 7400

namespace LeanProofs.IPRA.Algebra.FiniteSeries

open_ipra
open Coefficients
open LeanProofs.IPRA.Algebra.FiniteAlgebra.MonicBasis (basis subst_basis)
open MonicCoefficients (monic_unit_action)

variable [Coefficients] [ModularCoefficients] [MonicCoefficients] [CoordinateCoefficients]
  {n : ℕ} {Γ : List (Fm PTm n)}

omit [CoordinateCoefficients] in
/-- The unit of a monic packet is a reduced vector. -/
theorem unit_reduced (q F R S : PTm n)
    (hq : Γ ⊢[PRAAx] le two q) (hF : Γ ⊢[PRAAx] le one F) (hR : Γ ⊢[PRAAx] lt R (pw q F)) :
    Γ ⊢[PRAAx] coeffScale q F one (coeffUnit q F R S) ≐ coeffUnit q F R S :=
  (scalar_right_congr q F one (MonicCoefficients.unit_basis q F R S hq hF hR)).eqTrans
    ((scale_one_basis q F R S hq hF hR).eqTrans (MonicCoefficients.unit_basis q F R S hq hF hR).eqSymm)

/-- If `c·w = 1 − n` and `n^t = 0`, then `c·(w·Σ_{j<t} n^j) = 1`. -/
theorem unit_lift (q F R S c w m t : PTm n)
    (hq : Γ ⊢[PRAAx] le two q) (hF : Γ ⊢[PRAAx] le one F) (hR : Γ ⊢[PRAAx] lt R (pw q F))
    (defect : Γ ⊢[PRAAx] coeffMul q F R S c w ≐
      coeffAdd q F (coeffUnit q F R S) (coeffScale q F (pred q) m))
    (nil : Γ ⊢[PRAAx] coeffPower q F R S m t ≐ coeffZero q F) :
    Γ ⊢[PRAAx] coeffMul q F R S c (coeffMul q F R S w (geometric q F R S m t)) ≐ coeffUnit q F R S := by
  have pos := le_trans Common.one_le_two hq
  let G := geometric q F R S m t
  have gi : Γ ⊢[PRAAx] coeffAdd q F (coeffUnit q F R S) (coeffMul q F R S m G) ≐ G :=
    geometric_inverse q F R S m t pos hF nil
  have sub := coeff_sub_of_add q F (coeffUnit q F R S) (coeffMul q F R S m G) G pos
    (unit_reduced q F R S hq hF hR) (one_product q F R S m G pos) gi
  refine (coeff_mul_assoc q F R S c w G hq hF hR).eqSymm.eqTrans ?_
  refine (mul_pair_congr q F R S defect (.eqRefl G)).eqTrans ?_
  refine (add_mul_vec q F R S _ _ G pos).eqTrans ?_
  refine (sum_congr q F (monic_unit_action q F R S G hq hF hR)
    (coeff_scalar_left q F R S (pred q) m G pos)).eqTrans ?_
  exact (coeff_add_one_scaled q F G _ pos).eqTrans sub.eqSymm

omit [MonicCoefficients] [CoordinateCoefficients] in
/-- From `1 − c·w = m` to `c·w = 1 − m`. -/
theorem defect_of_difference (q F R S c w m : PTm n)
    (hq : Γ ⊢[PRAAx] le one q)
    (hu : Γ ⊢[PRAAx] coeffScale q F one (coeffUnit q F R S) ≐ coeffUnit q F R S)
    (hm : Γ ⊢[PRAAx] coeffScale q F one m ≐ m)
    (diff : Γ ⊢[PRAAx] coeffAdd q F (coeffUnit q F R S) (coeffScale q F (pred q) (coeffMul q F R S c w)) ≐ m) :
    Γ ⊢[PRAAx] coeffMul q F R S c w ≐ coeffAdd q F (coeffUnit q F R S) (coeffScale q F (pred q) m) := by
  have cw := one_product q F R S c w hq
  have add := coeff_add_of_sub q F m (coeffMul q F R S c w) (coeffUnit q F R S) hq cw hu diff.eqSymm
  exact coeff_sub_of_add q F (coeffMul q F R S c w) m (coeffUnit q F R S) hq cw hm
    ((add_comm_vec q F _ _).eqTrans add)

omit [MonicCoefficients] [CoordinateCoefficients] in
/-- A multiple of `p` is nilpotent when `q ∣ p^k`. -/
theorem scaled_nilpotent (q F R S p h k : PTm n)
    (hq : Γ ⊢[PRAAx] le two q) (hF : Γ ⊢[PRAAx] le one F) (hR : Γ ⊢[PRAAx] lt R (pw q F))
    (hpk : Γ ⊢[PRAAx] dvd q (pw p k)) :
    Γ ⊢[PRAAx] coeffPower q F R S (coeffScale q F p h) k ≐ coeffZero q F :=
  (coeff_power_scaled q F R S p h k hq hF hR).eqTrans
    (ModularCoefficients.coeff_scale_dvd q F (pw p k) _ (le_trans Common.one_le_two hq) hpk)

/-- An element that is a unit modulo `p` is a unit when `q ∣ p^k`: if `c·w = 1 − p·h`,
then `c·(w·Σ_{j<k} (p·h)^j) = 1`. -/
theorem unit_lift_scaled (q F R S c w p h k : PTm n)
    (hq : Γ ⊢[PRAAx] le two q) (hF : Γ ⊢[PRAAx] le one F) (hR : Γ ⊢[PRAAx] lt R (pw q F))
    (hpk : Γ ⊢[PRAAx] dvd q (pw p k))
    (defect : Γ ⊢[PRAAx] coeffMul q F R S c w ≐
      coeffAdd q F (coeffUnit q F R S) (coeffScale q F (pred q) (coeffScale q F p h))) :
    Γ ⊢[PRAAx] coeffMul q F R S c
      (coeffMul q F R S w (geometric q F R S (coeffScale q F p h) k)) ≐ coeffUnit q F R S :=
  unit_lift q F R S c w (coeffScale q F p h) k hq hF hR defect
    (scaled_nilpotent q F R S p h k hq hF hR hpk)

#print axioms unit_reduced
#print axioms unit_lift
#print axioms defect_of_difference
#print axioms scaled_nilpotent
#print axioms unit_lift_scaled

end LeanProofs.IPRA.Algebra.FiniteSeries
