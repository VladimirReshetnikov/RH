import IPRADerivations.AnalyticNumberTheory.GRH.Arithmetic.FiniteField.MonicOrbit
import IPRADerivations.AnalyticNumberTheory.GRH.Arithmetic.FiniteField.MonicCommute
import IPRADerivations.AnalyticNumberTheory.GRH.Arithmetic.FiniteField.Rotation

/-! Move the first factor past all later factors. The full
coefficient word is unchanged by starting at the next conjugate. -/

set_option autoImplicit false
set_option maxHeartbeats 650000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.WordField.Monic

open_ipra exports
open LeanProofs.IPRA.Foundations.ConstantRadixPacking (packed subst_packed packed_lt packed_digit)

variable {n : ℕ} {Γ : List (Fm PTm n)}

variable {p d H u : PTm n}

theorem orbit_head (h : Γ ⊢[PRAAx] valid p d H) (hu : Γ ⊢[PRAAx] lt u (pw p d))
    (k : PTm n) :
    Γ ⊢[PRAAx] orbit p d H u (succ k) ≐
      adjoin p d H (opposite p d u) k (orbit p d H (power p d H u p) k) := by
  ipra_induct k using [subst_orbit,subst_adjoin,subst_power,subst_opposite]
  · refine (push_factor _ _ _ _ _).eqTrans ?_
    ipra_rw [start,start,origin h hu] using [subst_adjoin,subst_opposite]
  · ipra_step [ih] with [h,hu] using
      [subst_valid,subst_orbit,subst_adjoin,subst_power,subst_opposite]
    refine (push_factor _ _ _ _ _).eqTrans ?_
    ipra_rw [ih,conjugate_next h hu,push_factor] using [subst_adjoin,subst_opposite]
    exact commute h (opposite_lt h (power_lt h _ _)) (opposite_lt h hu) (orbit_small h _ _)

theorem orbit_rotate (h : Γ ⊢[PRAAx] valid p d H) (hu : Γ ⊢[PRAAx] lt u (pw p d)) :
    Γ ⊢[PRAAx] orbit p d H (power p d H u p) d ≐ orbit p d H u d := by
  have ret := Common.pos_of_one_le h.andE₂.andE₁
  have c := conjugate_next h hu (pred d)
  ipra_rw [ret.eqSymm] at c using [subst_conjugate]
  have last := c.eqSymm.eqTrans (fixed h hu)
  have a := orbit_head h hu (pred d)
  have b := push_factor (Γ := Γ) p d H (power p d H u p) (pred d)
  ipra_rw [ret.eqSymm] at a using [subst_orbit]
  ipra_rw [ret.eqSymm,last] at b using [subst_orbit,subst_adjoin,subst_opposite]
  exact b.eqTrans a.eqSymm

#print axioms orbit_head
#print axioms orbit_rotate

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.WordField.Monic
