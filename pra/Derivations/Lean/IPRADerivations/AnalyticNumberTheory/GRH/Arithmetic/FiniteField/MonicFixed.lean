import IPRADerivations.AnalyticNumberTheory.GRH.Arithmetic.FiniteField.MonicRotation
import IPRADerivations.AnalyticNumberTheory.GRH.Arithmetic.FiniteField.MonicTwistFactor

/-! Frobenius rotates the monic conjugate product. At full
degree this fixes each coefficient, so the coefficient is
represented by a single base-p digit. -/

set_option autoImplicit false
set_option maxHeartbeats 650000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.WordField.Monic

open_ipra exports
open LeanProofs.IPRA.Foundations.ConstantRadixPacking (packed subst_packed packed_lt packed_digit)

variable {n : ℕ} {Γ : List (Fm PTm n)}

variable {p d H u : PTm n}

theorem opposite_power (h : Γ ⊢[PRAAx] valid p d H) (hu : Γ ⊢[PRAAx] lt u (pw p d)) :
    Γ ⊢[PRAAx] power p d H (opposite p d u) p ≐ opposite p d (power p d H u p) := by
  refine (frobenius_sub h (zero_lt_pw (pos h) _) hu).eqTrans ?_
  ipra_rw [scalar_fixed h (pos h)] using [subst_minus]

theorem twist_orbit (h : Γ ⊢[PRAAx] valid p d H) (hu : Γ ⊢[PRAAx] lt u (pw p d))
    (k : PTm n) :
    Γ ⊢[PRAAx] twist p d H k (orbit p d H u k) ≐ orbit p d H (power p d H u p) k := by
  ipra_induct k using [subst_twist,subst_orbit,subst_power]
  · exact (twist_empty h _).eqTrans (start _ _ _ _).eqSymm
  · ipra_step [ih] with [h,hu] using [subst_valid,subst_twist,subst_orbit,subst_power]
    ipra_rw [push_factor,push_factor] using [subst_twist]
    refine (twist_adjoin h (opposite_lt h (power_lt h _ _)) (orbit_small h _ _)).eqTrans ?_
    ipra_rw [ih,opposite_power h (power_lt h _ _),conjugate_power h hu]
      using [subst_adjoin,subst_opposite]

theorem fixed_coeff (h : Γ ⊢[PRAAx] valid p d H) (hu : Γ ⊢[PRAAx] lt u (pw p d))
    (i : PTm n) : Γ ⊢[PRAAx] lt (lower p d (orbit p d H u d) i) p := by
  have e := (twist_orbit h hu d).eqTrans (orbit_rotate h hu)
  refine constant_of_fixed h (lower_lt h _ _) ((twist_all h (orbit_small h u d) i).eqSymm.eqTrans ?_)
  ipra_rw [e] using [subst_lower]

#print axioms opposite_power
#print axioms twist_orbit
#print axioms fixed_coeff

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.WordField.Monic
