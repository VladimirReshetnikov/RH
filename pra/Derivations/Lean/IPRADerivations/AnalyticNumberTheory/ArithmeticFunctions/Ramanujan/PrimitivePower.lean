import IPRADerivations.AnalyticNumberTheory.ArithmeticFunctions.Ramanujan.DivisorCancellation

/-! # A primitive power row is an eigenvector of the Ramanujan matrix

For 0 ≤ j < D and a separated Dth root W the sum of W^i times
the shifted Ramanujan sum at j−i equals D W^j. We obtain the identity
separately for the two natural parts of the signed sum, so no subtraction
or division in the coefficient algebra is necessary. -/

set_option autoImplicit false
set_option maxHeartbeats 1600000
set_option maxRecDepth 8800

namespace LeanProofs.IPRA.AnalyticNumberTheory.Ramanujan

open_ipra
open LeanProofs.IPRA.Algebra.FiniteSeries
open LeanProofs.IPRA.Algebra.FiniteSeries.Coefficients

variable [Coefficients] [ModularCoefficients] {n : ℕ} {Γ : List (Fm PTm n)} {q F R S W D j : PTm n}

theorem divisor_exchange (side : Bool) (F R S W D j : PTm n) (hq : Γ ⊢[PRAAx] le one q) :
    Γ ⊢[PRAAx] scalarPowerSum (shiftedPart side) q F R S W D (pairT D j) ≐
      coeffSum (scalarPowerColumn (shiftedDivisor side)) q F (succ D)
        (productData q F R S W (pairT D (pairT D j))) := by
  refine scalar_power_exchange _ (transposeBody (shiftedDivisor side)) _ _ _ _ _ _ _ _ _
    (pairT D j) _ hq ?_ ?_
  · ipra_enter [_hi] using [subst_pairT]
    exact divisor_row side _ _ _
  ipra_enter [_hi,_ha] using [subst_pairT]
  exact transpose_at _ _ _ _

theorem primitive_part (side : Bool) (hq : Γ ⊢[PRAAx] le two q)
    (hF : Γ ⊢[PRAAx] le one F) (hR : Γ ⊢[PRAAx] lt R (pw q F))
    (hD : Γ ⊢[PRAAx] le one D) (hj : Γ ⊢[PRAAx] lt j D)
    (sep : Γ ⊢[PRAAx] separatedPowers q F R S W D) :
    Γ ⊢[PRAAx] scalarPowerSum (shiftedPart side) q F R S W D (pairT D j) ≐
      coeffScale q F (if side then D else zero) (coeffPower q F R S W j) := by
  have pos := le_trans Common.one_le_two hq
  have atOne : Γ ⊢[PRAAx] scalarPowerSum (shiftedDivisor side) q F R S W D
      (pairT one (pairT D j)) ≐ coeffScale q F (if side then D else zero) (coeffPower q F R S W j) := by
    apply scalar_power_delta _ _ _ _ _ pos hj
    cases side <;> simp only [Bool.false_eq_true,↓reduceIte] <;>
      ipra_enter [hi] with [hD,hj] using [subst_pairT]
    · exact divisor_one false hD hj hi
    · exact divisor_one true hD hj hi
  refine (divisor_exchange side F R S W D j pos).eqTrans ?_
  refine (fold_single_slot _ _ _ _ _ one pos (Order.lt_succ_of_le hD) ?_).eqTrans ?_
  · ipra_enter [_ha,off] with [hq,hF,hR,hD,sep] using
      [subst_pairT,subst_productData,subst_coeffZero,subst_separatedPowers,pw]
    exact (scalar_power_column_at _ _ _ _ _ _ _ _ _).eqTrans
      (off_unit_sum side _ hq hF hR hD sep off)
  have atSlot := (scalar_power_column_at (shiftedDivisor side) q F R S W D (pairT D j) one
    (Γ := Γ)).eqTrans atOne
  exact (sum_congr _ _ (.eqRefl _) atSlot).eqTrans (empty_add_scale _ _ _ pos)

theorem primitive_power_ramanujan (hq : Γ ⊢[PRAAx] le two q)
    (hF : Γ ⊢[PRAAx] le one F) (hR : Γ ⊢[PRAAx] lt R (pw q F))
    (hD : Γ ⊢[PRAAx] le one D) (hj : Γ ⊢[PRAAx] lt j D)
    (sep : Γ ⊢[PRAAx] separatedPowers q F R S W D) :
    Γ ⊢[PRAAx] (scalarPowerSum (shiftedPart true) q F R S W D (pairT D j) ≐
      coeffScale q F D (coeffPower q F R S W j)) ⋏
      scalarPowerSum (shiftedPart false) q F R S W D (pairT D j) ≐ coeffZero q F := by
  refine .andI (primitive_part true hq hF hR hD hj sep) ?_
  exact (primitive_part false hq hF hR hD hj sep).eqTrans
    (ModularCoefficients.coeff_scale_dvd _ _ zero _ (le_trans Common.one_le_two hq) (rem_zero _))

#print axioms divisor_exchange
#print axioms primitive_part
#print axioms primitive_power_ramanujan

end LeanProofs.IPRA.AnalyticNumberTheory.Ramanujan
