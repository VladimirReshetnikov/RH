import IPRADerivations.Analysis.Logarithm.PositiveAxis.Bounds.RationalNaturalLogarithm
import IPRADerivations.Analysis.RationalArithmetic.OrderBounds.GaussianBudgets.GaussianRationalSyntheticBounds

/-! # Compare integer powers with a rational exponential ceiling

The integer being bounded may vanish. Apply the logarithm only to
its positive dyadic majorant. -/

set_option autoImplicit false
set_option maxHeartbeats 580000

namespace LeanProofs.IPRA.Analysis.RationalLogarithmRate

open_ipra
open GaussianRationalMetric (comparison_of_cleared)
open GaussianRationalSyntheticBounds (natCode natCode_order natCode_represents)
open RationalArgmin (rationalLE transitive)
open RationalIntegerNormalization (normalize normalize_preserves_value)

variable {n : ℕ} {Γ : List (Fm PTm n)} {b D W q e : PTm n} {a : ZT n}

theorem dyadic_ceiling (hd : Γ ⊢[PRAAx] le one D)
    (bound : Γ ⊢[PRAAx] le b (pw two W))
    (fit : Γ ⊢[PRAAx] zle (ZT.ofNat (D*W)) a) :
    Γ ⊢[PRAAx] rationalLE (natCode b) (normalize (ZT.ofNat (top D a)) (bottom D a)) := by
  let X := pw two W
  have log := under_dyadic (pw_one_le Common.one_le_two W) (le_refl X)
    (show Γ ⊢[PRAAx] zle (ZT.ofNat W) (ZT.ofNat W) by ipra_zle 0)
  have scaled : Γ ⊢[PRAAx] under X one D (ZT.ofNat (D*W)) :=
    change_scale (le_refl _) hd log (by ipra_ring)
  have pos := (paid D a hd).andE₁.andE₂
  have h := fits X one D a hd (under_weaken hd scaled fit)
  exact transitive (natCode_order _ _ bound) (comparison_of_cleared _ _ _ _ _ _ (le_refl _) pos
    (natCode_represents X) (normalize_preserves_value _ _ pos) (le_congr (mul_comm _ _) (.eqRefl _) h))

theorem cube_power_ceiling (hd : Γ ⊢[PRAAx] le one D)
    (base : Γ ⊢[PRAAx] le q (pw two W))
    (height : Γ ⊢[PRAAx] le b (pw q e))
    (fit : Γ ⊢[PRAAx] zle (ZT.ofNat (D*(num 3*W*e))) a) :
    Γ ⊢[PRAAx] rationalLE (natCode (b*(pw q e*pw q e)))
      (normalize (ZT.ofNat (top D a)) (bottom D a)) := by
  have h := le_congr (.eqRefl _) (pw_pow _ _ _) (pw_le_pw e base)
  have t := Common.mul_le_mul (le_trans height h) (Common.mul_le_mul h h)
  refine dyadic_ceiling (W := W*e+(W*e+W*e)) hd ?_ (by ipra_zle zsl fit)
  exact le_congr (.eqRefl _) ((congrMul (.eqRefl _) (pw_add two (W*e) (W*e)).eqSymm).eqTrans
    (pw_add _ _ _).eqSymm) t

#print axioms dyadic_ceiling
#print axioms cube_power_ceiling

end LeanProofs.IPRA.Analysis.RationalLogarithmRate
