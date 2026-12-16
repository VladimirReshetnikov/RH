import IPRADerivations.Algebra.FiniteSeries.TranslatedSpeed

/-! # A square root of one near a scalar is that scalar

In a monic packet, let `x = s·1 + n` with a scalar `s`, `s² ≡ 1` modulo `q`,
and a nilpotent `n`. If `x² = 1` and `2s` is invertible modulo `q`, then
`n = 0` (`scalar_square_root`), so `x = s·1` (`square_root_is_scalar`).
Expanding the square gives `2s·n + n² = 0`, hence `n = N·n` for the nilpotent
`N = −(2s)⁻¹·n`, and the finite Nakayama lemma applies.

This is the step from "the coefficient at `p²` of multiplication by `p`
squares to one" (`prime_leading_square`) to "that coefficient is a scalar",
in a packet whose reduction is local: there every element is a scalar plus a
nilpotent, and a scalar with square one modulo a prime is `±1`. -/

set_option autoImplicit false
set_option maxHeartbeats 2400000
set_option maxRecDepth 7400

namespace LeanProofs.IPRA.Algebra.FiniteSeries

open_ipra
open Coefficients
open MonicCoefficients (monic_unit_action)

variable [Coefficients] [ModularCoefficients] [MonicCoefficients] [CoordinateCoefficients]
  {n : ℕ} {Γ : List (Fm PTm n)}

/-- If `(s·1 + m)² = 1` with `s² ≡ 1`, `2s` invertible and `m` nilpotent, then `m = 0`. -/
theorem scalar_square_root (q F R S s w m K : PTm n)
    (hq : Γ ⊢[PRAAx] le two q) (hF : Γ ⊢[PRAAx] le one F) (hR : Γ ⊢[PRAAx] lt R (pw q F))
    (hm : Γ ⊢[PRAAx] coeffScale q F one m ≐ m)
    (nil : Γ ⊢[PRAAx] coeffPower q F R S m K ≐ coeffZero q F)
    (hs : Γ ⊢[PRAAx] rem (s * s) q ≐ one)
    (hw : Γ ⊢[PRAAx] rem (two * s * w) q ≐ one)
    (sq : Γ ⊢[PRAAx] coeffMul q F R S (coeffAdd q F (coeffScalar q F R S s) m)
      (coeffAdd q F (coeffScalar q F R S s) m) ≐ coeffUnit q F R S) :
    Γ ⊢[PRAAx] m ≐ coeffZero q F := by
  letI : UnitalCoefficients := ⟨fun q F R S A hq hF hR => monic_unit_action q F R S A hq hF hR⟩
  have pos := le_trans Common.one_le_two hq
  let e := coeffUnit q F R S
  let A := coeffScalar q F R S s
  let mm := coeffMul q F R S m m
  let sm := coeffScale q F s m
  have he : Γ ⊢[PRAAx] coeffScale q F one e ≐ e := coeff_unit_one q F R S hq hF hR
  have hAA : Γ ⊢[PRAAx] coeffMul q F R S A A ≐ e := scalar_units_inverse q F R S s s hq hF hR hs
  have hem : Γ ⊢[PRAAx] coeffMul q F R S e m ≐ m := coeff_unit_mul_of_red q F R S m hq hF hR hm
  have hme : Γ ⊢[PRAAx] coeffMul q F R S m e ≐ m := coeff_mul_unit_of_red q F R S m hq hF hR hm
  have hAm : Γ ⊢[PRAAx] coeffMul q F R S A m ≐ sm :=
    (coeff_scalar_left q F R S s e m pos).eqTrans (scalar_right_congr q F s hem)
  have hmA : Γ ⊢[PRAAx] coeffMul q F R S m A ≐ sm :=
    (coeff_scalar_right q F R S s m e pos hF).eqTrans (scalar_right_congr q F s hme)
  -- expand the square
  have expand : Γ ⊢[PRAAx] coeffMul q F R S (coeffAdd q F A m) (coeffAdd q F A m) ≐
      coeffAdd q F (coeffAdd q F e sm) (coeffAdd q F sm mm) :=
    (add_mul_vec q F R S A m (coeffAdd q F A m) pos).eqTrans
      (sum_congr q F
        ((mul_add_vec q F R S A A m pos).eqTrans (sum_congr q F hAA hAm))
        ((mul_add_vec q F R S m A m pos).eqTrans (sum_congr q F hmA (.eqRefl mm))))
  let T := coeffAdd q F (coeffScale q F (s + s) m) mm
  have hT : Γ ⊢[PRAAx] coeffScale q F one T ≐ T :=
    coeff_scale_one_add q F _ _ pos (coeff_scale_one_scale q F (s + s) m pos) (one_product q F R S m m pos)
  have regroup : Γ ⊢[PRAAx] coeffAdd q F (coeffAdd q F e sm) (coeffAdd q F sm mm) ≐ coeffAdd q F T e := by
    refine (add_assoc_vec q F e sm (coeffAdd q F sm mm) pos).eqTrans ?_
    refine (add_comm_vec q F e _).eqTrans (sum_congr q F ?_ (.eqRefl e))
    refine (add_assoc_vec q F sm sm mm pos).eqSymm.eqTrans (sum_congr q F ?_ (.eqRefl mm))
    exact (scalar_add_vec q F s s m pos).eqSymm
  have sumT : Γ ⊢[PRAAx] coeffAdd q F T e ≐ e := regroup.eqSymm.eqTrans (expand.eqSymm.eqTrans sq)
  -- `2s·m + m² = 0`
  have T0 : Γ ⊢[PRAAx] T ≐ coeffZero q F :=
    (coeff_sub_of_add q F T e e pos hT he sumT).eqTrans (coeff_add_neg_of_red q F e pos he)
  have lin : Γ ⊢[PRAAx] coeffScale q F (s + s) m ≐ coeffScale q F (pred q) mm :=
    (coeff_sub_of_add q F _ mm (coeffZero q F) pos (coeff_scale_one_scale q F (s + s) m pos)
      (one_product q F R S m m pos) T0).eqTrans (zero_scalar q F (pred q) mm pos)
  -- `m = N·m` with `N = (w·(q−1))·m`
  let N := coeffScale q F (w * pred q) m
  have fix : Γ ⊢[PRAAx] m ≐ coeffMul q F R S N m := by
    refine hm.eqSymm.eqTrans ?_
    refine (coeff_scale_congr_scalar q F m hw.eqSymm).eqTrans ?_
    refine (coeff_scale_rem q F (two * s * w) m pos).eqSymm.eqTrans ?_
    refine (coeff_scale_congr_scalar q F m
      (by ipra_ring : Γ ⊢[PRAAx] two * s * w ≐ w * (s + s))).eqTrans ?_
    refine (scale_mul q F w (s + s) m pos).eqSymm.eqTrans ?_
    refine (scalar_right_congr q F w lin).eqTrans ?_
    refine (scale_mul q F w (pred q) mm pos).eqTrans ?_
    exact (coeff_scalar_left q F R S (w * pred q) m m pos).eqSymm
  have nilN : Γ ⊢[PRAAx] coeffPower q F R S N K ≐ coeffZero q F :=
    (coeff_power_scaled q F R S (w * pred q) m K hq hF hR).eqTrans
      ((scalar_right_congr q F _ nil).eqTrans (scalar_zero_vec q F _))
  exact nakayama_zero_of_fixed q F R S N K m hq hF hR hm nilN fix

/-- A square root of one of the form `s·1 + m`, `m` nilpotent, equals `s·1`. -/
theorem square_root_is_scalar (q F R S s w m K : PTm n)
    (hq : Γ ⊢[PRAAx] le two q) (hF : Γ ⊢[PRAAx] le one F) (hR : Γ ⊢[PRAAx] lt R (pw q F))
    (hm : Γ ⊢[PRAAx] coeffScale q F one m ≐ m)
    (nil : Γ ⊢[PRAAx] coeffPower q F R S m K ≐ coeffZero q F)
    (hs : Γ ⊢[PRAAx] rem (s * s) q ≐ one)
    (hw : Γ ⊢[PRAAx] rem (two * s * w) q ≐ one)
    (sq : Γ ⊢[PRAAx] coeffMul q F R S (coeffAdd q F (coeffScalar q F R S s) m)
      (coeffAdd q F (coeffScalar q F R S s) m) ≐ coeffUnit q F R S) :
    Γ ⊢[PRAAx] coeffAdd q F (coeffScalar q F R S s) m ≐ coeffScalar q F R S s := by
  have pos := le_trans Common.one_le_two hq
  have m0 := scalar_square_root q F R S s w m K hq hF hR hm nil hs hw sq
  exact (sum_congr q F (.eqRefl _) m0).eqTrans
    (coeff_add_zero_of_red q F _ pos (coeff_scale_one_scale q F s (coeffUnit q F R S) pos))

#print axioms scalar_square_root
#print axioms square_root_is_scalar

end LeanProofs.IPRA.Algebra.FiniteSeries
