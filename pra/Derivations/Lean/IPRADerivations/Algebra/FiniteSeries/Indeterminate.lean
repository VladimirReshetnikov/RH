import IPRADerivations.Algebra.FiniteSeries.MonomialOrder
import IPRADerivations.Algebra.FiniteSeries.WordFrobenius

/-! # The indeterminate and its powers at fixed truncation -/

set_option autoImplicit false
set_option maxHeartbeats 1300000
set_option maxRecDepth 7400

namespace LeanProofs.IPRA.Algebra.FiniteSeries

open_ipra
open Coefficients
open LeanProofs.IPRA.AnalyticNumberTheory

variable [Coefficients] {n : ℕ} {Γ : List (Fm PTm n)}

def indeterminateJet (q F R S N : PTm n) :=
  jetMonomial q F N one (coeffUnit q F R S)
omit [Coefficients] in
ipra_subst indeterminateJet [subst_jetMonomial,subst_coeffUnit]

theorem coeff_unit_power (q F R S m : PTm n)
    (hq : Γ ⊢[PRAAx] le two q) (hF : Γ ⊢[PRAAx] le one F) (hR : Γ ⊢[PRAAx] lt R (pw q F)) :
    Γ ⊢[PRAAx] coeffPower q F R S (coeffUnit q F R S) m ≐ coeffUnit q F R S := by
  ipra_induct m using [subst_coeffPower,subst_coeffUnit]
  · exact coeff_power_zero _ _ _ _ _
  · ipra_step [ih] with [hq,hF,hR] using [subst_coeffPower,subst_coeffUnit]
    refine (coeff_power_succ _ _ _ _ _ _).eqTrans ?_
    exact (mul_pair_congr _ _ _ _ ih (.eqRefl _)).eqTrans (unit_square _ _ _ _ hq hF hR)

theorem indeterminate_power (q F R S N m : PTm n)
    (hq : Γ ⊢[PRAAx] le two q) (hF : Γ ⊢[PRAAx] le one F) (hR : Γ ⊢[PRAAx] lt R (pw q F)) :
    Γ ⊢[PRAAx] jetPower q F R S N (indeterminateJet q F R S N) m ≐
      jetMonomial q F N m (coeffUnit q F R S) :=
  (jet_monomial_power _ _ _ _ _ _ _ _ (le_trans Common.one_le_two hq)).eqTrans
    (jet_monomial_congr _ _ _ (one_mul _) (coeff_unit_power _ _ _ _ _ hq hF hR))

omit [Coefficients] in
theorem univariate_cut (d p : PTm n) (hp : Γ ⊢[PRAAx] le two p) :
    Γ ⊢[PRAAx] le (succ d) (one * pw p (succ d)) :=
  le_congr (.eqRefl _) (one_mul _).eqSymm (le_of_lt (Valuation.lt_pw hp (succ d)))

#print axioms coeff_unit_power
#print axioms indeterminate_power
#print axioms univariate_cut

end LeanProofs.IPRA.Algebra.FiniteSeries
