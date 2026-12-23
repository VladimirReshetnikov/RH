import IPRADerivations.AnalyticNumberTheory.ArithmeticFunctions.Ramanujan.ShiftedDivisor
import IPRADerivations.Algebra.FiniteSeries.ScalarPowerDelta
import IPRADerivations.Algebra.FiniteSeries.CoprimePowers

/-! # A primitive power annihilates the proper divisor terms

Work in a coefficient algebra at arbitrary precision. For a divisor
a > 1 of D the weights repeat in blocks of length D/a. Separation
makes the geometric sum over those blocks vanish. -/

set_option autoImplicit false
set_option maxHeartbeats 1500000
set_option maxRecDepth 8800

namespace LeanProofs.IPRA.AnalyticNumberTheory.Ramanujan

open_ipra
open LeanProofs.IPRA.Algebra.FiniteSeries
open LeanProofs.IPRA.Algebra.FiniteSeries.Coefficients
open GRH.JacobiCoprimeMobius (coefficient)
open ShiftedDivisors (subst_modSub)

variable {n : ℕ} {Γ : List (Fm PTm n)} {q F R S W D a : PTm n}

theorem divisor_row (side : Bool) (D j i : PTm n) :
    Γ ⊢[PRAAx] inst2 (shiftedPart side) i (pairT D j) ≐
      ap2 (sumF (transposeBody (shiftedDivisor side))) (succ D) (pairT i (pairT D j)) := by
  refine (shifted_part_at side D j i).eqTrans ?_
  unfold part
  apply sum_congr_bounded
  ipra_enter [_ha] using [subst_pairT,subst_modSub]
  exact (part_at side _ _ _).eqTrans ((shifted_divisor_at side _ _ _ _).eqSymm.eqTrans
    (transpose_at _ _ _ _).eqSymm)

theorem divisor_cycles (side : Bool) (j : PTm n)
    (hD : Γ ⊢[PRAAx] le one D) (fact : Γ ⊢[PRAAx] D ≐ a * quo D a) :
    Γ ⊢[PRAAx] blockPeriodic (shiftedDivisor side) (quo D a) a (pairT a (pairT D j)) := by
  unfold blockPeriodic
  ipra_enter [_hb,_hi] with [hD,fact] using [subst_pairT,quo,subst_ap2]
  exact divisor_periodic side _ _ _ hD fact

variable [Coefficients] [ModularCoefficients]

theorem divisor_column_zero (side : Bool) (F R S W j : PTm n)
    (hq : Γ ⊢[PRAAx] le one q) (h : Γ ⊢[PRAAx] coefficient (mobius side) D a ≐ zero) :
    Γ ⊢[PRAAx] scalarPowerSum (shiftedDivisor side) q F R S W D (pairT a (pairT D j)) ≐
      coeffZero q F := by
  apply scalar_power_sum_zero _ _ _ _ hq
  ipra_enter [_hi] with [h] using [subst_pairT,GRH.JacobiCoprimeMobius.subst_coefficient]
  exact divisor_vanish side _ _ h

theorem proper_divisor_sum (side : Bool) (j : PTm n)
    (hq : Γ ⊢[PRAAx] le two q) (hF : Γ ⊢[PRAAx] le one F) (hR : Γ ⊢[PRAAx] lt R (pw q F))
    (hD : Γ ⊢[PRAAx] le one D) (sep : Γ ⊢[PRAAx] separatedPowers q F R S W D)
    (ha : Γ ⊢[PRAAx] le two a) (hit : Γ ⊢[PRAAx] rem D a ≐ zero) :
    Γ ⊢[PRAAx] scalarPowerSum (shiftedDivisor side) q F R S W D (pairT a (pairT D j)) ≐
      coeffZero q F := by
  let w := quo D a
  have fit := fitting_divisor D a hD (le_trans Common.one_le_two ha) hit
  have fact := fit.andE₂.andE₂
  have step := separated_root_of_factor hq hF hR sep fact ha fit.andE₁
  have length := fact.eqTrans (mul_comm a w)
  have period := (coeff_power_congr q F R S (.eqRefl W) length.eqSymm).eqTrans sep.andE₁
  have zeroes := fold_periodic_powers_zero _ _ _ _ _ _ _ _ _ hq hF hR period step.andE₂
    (divisor_cycles side j hD fact)
  exact (scalar_power_length _ _ _ _ _ _ _ length).eqTrans zeroes

theorem off_unit_sum (side : Bool) (j : PTm n)
    (hq : Γ ⊢[PRAAx] le two q) (hF : Γ ⊢[PRAAx] le one F) (hR : Γ ⊢[PRAAx] lt R (pw q F))
    (hD : Γ ⊢[PRAAx] le one D) (sep : Γ ⊢[PRAAx] separatedPowers q F R S W D)
    (off : Γ ⊢[PRAAx] neg (one ≐ a)) :
    Γ ⊢[PRAAx] scalarPowerSum (shiftedDivisor side) q F R S W D (pairT a (pairT D j)) ≐
      coeffZero q F := by
  have pos := le_trans Common.one_le_two hq
  ipra_rcases eq_or_ne a zero as empty | nz with [pos,hq,hF,hR,hD,sep,off]
  · exact divisor_column_zero side _ _ _ _ _ pos (coefficient_zero_index side D a empty)
  have ha := Order.lt_of_le_of_ne (OrderTactics.one_le_of_ne_zero nz) off
  ipra_rcases eq_or_ne (rem D a) zero as hit | miss with [pos,hq,hF,hR,hD,sep,ha]
  · exact proper_divisor_sum side j hq hF hR hD sep ha hit
  exact divisor_column_zero side _ _ _ _ _ pos (coefficient_nondivisor side D a miss)

#print axioms divisor_row
#print axioms divisor_cycles
#print axioms divisor_column_zero
#print axioms proper_divisor_sum
#print axioms off_unit_sum

end LeanProofs.IPRA.AnalyticNumberTheory.Ramanujan
