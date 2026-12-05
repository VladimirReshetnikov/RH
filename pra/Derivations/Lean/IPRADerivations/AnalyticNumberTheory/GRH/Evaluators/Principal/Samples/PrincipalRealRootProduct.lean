import IPRADerivations.AnalyticNumberTheory.GRH.Evaluators.Principal.Samples.PrincipalRealLeftWeight
import IPRADerivations.AnalyticNumberTheory.GRH.Evaluators.Principal.Samples.PrincipalRealAxisHead
import IPRADerivations.Analysis.Inequalities.NonnegativeArithmetic.RationalNonnegativePowerOrder

/-! Multiplication and separation of literal real Dirichlet weights on
a common dyadic denominator. The rounding errors are measured in integer
units so that finite coprime prefix sums can retain their signs. -/

set_option autoImplicit false
set_option maxHeartbeats 550000
namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.PrincipalRealRootProduct

open_ipra
open LeanProofs.IPRA.Analysis
open GaussianCoefficientNameBounds (unit unit_positive)
open GaussianRationalHorner (positive_product)
open RationalNonnegativePowerOrder (natural_power_order_reflect)
variable {n : ℕ} {Γ : List (Fm PTm n)}

private theorem factors (x y d m a b : PTm n) : Γ ⊢[PRAAx]
    (pw x b*pw d a)*(pw y b*pw m a) ≐ pw (d*m) a*pw (x*y) b := by
  have e := natEq (pw_mul_bases (Γ := Γ) d m a)
  have f := natEq (pw_mul_bases (Γ := Γ) x y b)
  apply deriveNat
  ipra_simps
  rw [e,f]
  ring

private theorem scaled (D w d m a b : PTm n) : Γ ⊢[PRAAx]
    pw D b*(pw w b*pw (d*m) a) ≐ pw (d*m) a*pw (D*w) b := by
  have e := natEq (pw_mul_bases (Γ := Γ) D w b)
  apply deriveNat
  ipra_simps
  rw [e]
  ring

/-- The product of the two rounded weights is at most one dyadic unit
above the rounded weight at the product index. Conversely the latter
lies below the product of the successor weights. -/
theorem product (K a b d m : PTm n) (hb : Γ ⊢[PRAAx] le one b) (hd : Γ ⊢[PRAAx] le one d)
    (hm : Γ ⊢[PRAAx] le one m) :
    let D := unit K
    let x := rootWeight K a b d
    let y := rootWeight K a b m
    let w := rootWeight K a b (d*m)
    Γ ⊢[PRAAx] le (x*y) (D*succ w) ⋏ le (D*w) (succ x*succ y) := by
  intro D x y w
  have hdm := positive_product d m hd hm
  have hC := Common.pos_of_one_le (pw_one_le hdm a)
  have hD : Γ ⊢[PRAAx] pw two (K*b) ≐ pw D b := (pw_pow two K b).eqSymm
  have down := Common.mul_le_mul (rw_spec_le K a b d hb) (rw_spec_le K a b m hb)
  have up := Common.mul_le_mul (PrincipalRealLeftWeight.next_bound K a b d hd) (PrincipalRealLeftWeight.next_bound K a b m hm)
  have low := mul_le_mul_left (pw D b) (rw_spec_le K a b (d*m) hb)
  have high := mul_le_mul_left (pw D b) (PrincipalRealLeftWeight.next_bound K a b (d*m) hdm)
  refine .andI ?_ ?_
  · apply natural_power_order_reflect _ _ _ hb
    apply mul_le_cancel_at hC
    exact le_trans (le_congr (factors x y d m a b) (congrMul hD (.eqRefl _)) down)
      (le_congr (.eqRefl _) (scaled D (succ w) d m a b) high)
  · apply natural_power_order_reflect _ _ _ hb
    apply mul_le_cancel_at hC
    exact le_trans (le_congr (scaled D w d m a b) (.eqRefl _) low)
      (le_congr (congrMul hD (.eqRefl _)) (factors (succ x) (succ y) d m a b) up)

/-- On and to the right of the half line, every Euler factor with
integer index at least two removes at most three quarters of a unit. -/
theorem three_quarters (K a b d : PTm n) (hb : Γ ⊢[PRAAx] le one b)
    (half : Γ ⊢[PRAAx] le b (two*a)) (hd : Γ ⊢[PRAAx] le two d) :
    Γ ⊢[PRAAx] le (num 4*rootWeight K a b d) (num 3*unit K) := by
  let w := rootWeight K a b d
  let D := unit K
  have room := le_trans (pw_le_pw_exp Common.one_le_two half) (pw_le_pw (two*a) hd)
  have m := le_congr (.eqRefl _) (Common.pw_double d a) room
  have spec := rw_spec_le K a b d hb
  have sq := Common.mul_le_mul spec spec
  have lead := mul_le_mul_left (pw w b*pw w b) m
  have reflected : Γ ⊢[PRAAx] le (two*(w*w)) (D*D) := by
    apply natural_power_order_reflect _ _ _ hb
    have l := (pw_mul_bases (Γ := Γ) two (w*w) b).eqTrans (congrMul (.eqRefl _) (pw_mul_bases w w b))
    have r := (pw_mul_bases (Γ := Γ) D D b).eqTrans (congrMul (pw_pow two K b) (pw_pow two K b))
    exact le_trans (le_congr ((mul_comm _ _).eqTrans l.eqSymm) (by ipra_ring : Γ ⊢[PRAAx] (pw w b*pw w b)*(pw d a*pw d a) ≐ (pw w b*pw d a)*(pw w b*pw d a)) lead)
      (le_congr (.eqRefl _) r.eqSymm sq)
  apply natural_power_order_reflect _ _ two Common.one_le_two
  apply le_congr (Common.pw_two _).eqSymm (Common.pw_two _).eqSymm
  change Γ ⊢[PRAAx] le ((num 4*w)*(num 4*w)) ((num 3*D)*(num 3*D))
  ipra_le 8*sl reflected+sl (zero_le (D*D))

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.PrincipalRealRootProduct
