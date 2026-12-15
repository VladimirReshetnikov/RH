import IPRADerivations.Algebra.DividedPowers.QuadraticWeight

/-! # Recover the quadratic weight from a denominator with linear coefficient 2K -/

set_option autoImplicit false
set_option maxHeartbeats 1300000

namespace LeanProofs.IPRA.Algebra.DividedPowers.TableRing

open_ipra
open LeanProofs.IPRA.Algebra.FiniteSeries
open Coefficients

variable [Coefficients] [ModularCoefficients] {n : ℕ} {Γ : List (Fm PTm n)}

theorem quadratic_weight_slope (c : TableContext Γ) (p δ β K : PTm n)
    (hn : Γ ⊢[PRAAx] le one c.N) (odd : Γ ⊢[PRAAx] rem c.q two ≐ one)
    (fixed : FixedCoefficient c β) (hK : FixedCoefficient c K)
    (slope : tableScalar c δ * constantTable c β = 2 * constantTable c K) :
    let L := coeffScale c.q c.F
    Γ ⊢[PRAAx] L δ (quadraticWeight c.q c.F p β) ≐ L (pred c.q) (L p K) := by
  intro L
  have h : FixedCoefficient c (quadraticWeight c.q c.F p β) := ((fixed.scale p).scale _).scale _
  have twoUnit : IsUnit (2 : Carrier c) :=
    isUnit_iff_exists_inv.mpr ⟨_, (table_double_half c odd _).trans (constant_table_one c)⟩
  refine (h.scale δ).eq_of_constant ((hK.scale p).scale _) hn ?_
  have neg : constantTable c (L (pred c.q) (L p K)) = -(tableScalar c p * constantTable c K) :=
    (of_table_const_neg c _).trans (congrArg Neg.neg (constant_table_scale c p K))
  rw [neg, constant_table_scale]
  apply twoUnit.mul_right_cancel
  linear_combination tableScalar c δ * quadratic_weight_double c p β odd - tableScalar c p * slope

#print axioms quadratic_weight_slope

end LeanProofs.IPRA.Algebra.DividedPowers.TableRing
