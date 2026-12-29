import IPRADerivations.Analysis.RationalArithmetic.Powers.RationalPowerBounds.RationalPowerOrder
import IPRADerivations.Analysis.RationalArithmetic.OrderBounds.RationalTraceBounds

/-! # Exponent order for a rational base at least one -/

set_option autoImplicit false

namespace LeanProofs.IPRA.Analysis.RationalPowerOrder

open_ipra
open RationalArgmin (rationalEq rationalLE rationalLE_congr subst_rationalLE eq_le reflexive transitive)
open RationalArithmetic (add)
open RationalDivision (positive rationalEq_refl rationalEq_symm rationalEq_add_zero_right
  rationalEq_multiply_one_right)
open RationalEnergyComparison (cancel_add)
open RationalGaussianEmbedding (scalarOne subst_scalarOne)
open RationalOrderLaws (rationalLE_of_rationalEq_left rationalLE_of_rationalEq_right
  rationalLE_of_add_nonneg positive_nonneg positive_of_le_pos rationalLE_mul_pos_left
  not_positive_of_le_zero cancel_positive_rationalLE)
open RationalRepresentationOrder (scalar_one_positive)
open RationalScalarPowerGaussianEmbedding (power subst_power power_succ)

variable {n : ℕ} {Γ : List (Fm PTm n)} {a c i j : PTm n}

private theorem power_le_next (k : PTm n) (ha : Γ ⊢[PRAAx] rationalLE scalarOne a) :
    Γ ⊢[PRAAx] rationalLE (power a k) (power a (succ k)) := by
  have pos := positive_power a k (positive_of_le_pos scalar_one_positive ha)
  exact rationalLE_congr (.eqRefl _) (power_succ a k).eqSymm
    (rationalLE_of_rationalEq_left (rationalEq_multiply_one_right _) (rationalLE_mul_pos_left pos ha))

theorem exponent_monotone (ha : Γ ⊢[PRAAx] rationalLE scalarOne a) (h : Γ ⊢[PRAAx] le i j) :
    Γ ⊢[PRAAx] rationalLE (power a i) (power a j) := by
  have extend (k : PTm n) : Γ ⊢[PRAAx] rationalLE (power a i) (power a (i+k)) := by
    ipra_induct k using [subst_rationalLE, subst_power]
    · exact rationalLE_congr (.eqRefl _) (power_congr_term (.eqRefl a) (add_zero i).eqSymm)
        (reflexive (power a i))
    ipra_step [ih] with [ha] using [subst_rationalLE, subst_power, subst_scalarOne]
    exact rationalLE_congr (.eqRefl _) (power_congr_term (.eqRefl _) (add_succ _ _).eqSymm)
      (transitive ih (power_le_next _ ha))
  exact rationalLE_congr (.eqRefl _) (power_congr_term (.eqRefl a) (eq_add_of_le h).eqSymm)
    (extend (monus j i))

/-- If the base exceeds one, the order of the powers determines the order of the exponents. -/
theorem exponent_le_of_power_le (hc : Γ ⊢[PRAAx] positive c)
    (h : Γ ⊢[PRAAx] rationalLE (power (add scalarOne c) i) (power (add scalarOne c) j)) :
    Γ ⊢[PRAAx] le i j := by
  ipra_cases lt_or_le j i as [ltji,leij] with [hc,h]
  · let a := add scalarOne c
    have ha := rationalLE_of_add_nonneg (positive_nonneg hc) (rationalEq_refl a)
    have pos := positive_power a j (positive_of_le_pos scalar_one_positive ha)
    have step := transitive (exponent_monotone ha ltji) h
    have back := cancel_positive_rationalLE pos
      (rationalLE_of_rationalEq_right (rationalEq_symm (rationalEq_multiply_one_right _))
        (rationalLE_congr (power_succ a j) (.eqRefl _) step))
    exact not_positive_of_le_zero (cancel_add (rationalLE_of_rationalEq_right
      (rationalEq_symm (rationalEq_add_zero_right scalarOne)) back)) hc
  · exact leij

theorem exponent_injective (hc : Γ ⊢[PRAAx] positive c)
    (h : Γ ⊢[PRAAx] rationalEq (power (add scalarOne c) i) (power (add scalarOne c) j)) :
    Γ ⊢[PRAAx] i ≐ j :=
  le_antisymm (exponent_le_of_power_le hc (eq_le h))
    (exponent_le_of_power_le hc (eq_le (rationalEq_symm h)))

#print axioms exponent_monotone
#print axioms exponent_le_of_power_le
#print axioms exponent_injective

end LeanProofs.IPRA.Analysis.RationalPowerOrder
