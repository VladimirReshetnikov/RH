import IPRADerivations.Algebra.FiniteSeries.ShiftedSquare

/-! # Independence of lower powers of a shifted square

If the even powers below 2D agree in two presentations,
so do all powers of the shifted squares below D. -/

set_option autoImplicit false
set_option maxHeartbeats 1300000
set_option maxRecDepth 7400

namespace LeanProofs.IPRA.Algebra.FiniteSeries

open_ipra
open Coefficients

variable [Coefficients] {n : ℕ} {Γ : List (Fm PTm n)}

theorem even_agreement_at (q F R S r s Y y D i : PTm n)
    (h : Γ ⊢[PRAAx] evenAgreement q F R S r s Y y D)
    (hi : Γ ⊢[PRAAx] lt i D) :
    Γ ⊢[PRAAx] coeffPower q F R S Y (two*i) ≐ coeffPower q F r s y (two*i) := by
  ipra_elim h at i with [hi] using [evenAgreement,subst_coeffPower]

theorem shifted_powers_agree (q F R S r s Y y D i : PTm n)
    (hq : Γ ⊢[PRAAx] le two q) (hF : Γ ⊢[PRAAx] le one F)
    (hR : Γ ⊢[PRAAx] lt R (pw q F)) (hr : Γ ⊢[PRAAx] lt r (pw q F))
    (h : Γ ⊢[PRAAx] evenAgreement q F R S r s Y y D) (hi : Γ ⊢[PRAAx] lt i D) :
    Γ ⊢[PRAAx] coeffPower q F R S (shiftedSquare q F R S Y) i ≐
      coeffPower q F r s (shiftedSquare q F r s y) i := by
  refine (shifted_square_power _ _ _ _ _ _ hq hF hR).eqTrans
    (Prf.eqTrans ?_ (shifted_square_power _ _ _ _ _ _ hq hF hr).eqSymm)
  refine sum_congr _ _ (shifted_row_congr _ _ _ _ _ _ _ _ _ _ hq hF hR hr ?_)
    (even_agreement_at _ _ _ _ _ _ _ _ _ _ h hi)
  unfold evenAgreement at *
  ipra_enter [hj] with [hi] using [subst_coeffPower]
  exact h.allOpen.wk.impE (lt_of_lt_of_le hj (le_of_lt hi))

#print axioms even_agreement_at
#print axioms shifted_powers_agree

end LeanProofs.IPRA.Algebra.FiniteSeries
