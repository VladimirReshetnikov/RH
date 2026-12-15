import IPRADerivations.Algebra.FiniteSeries.CoefficientPowers
import IPRADerivations.Algebra.FiniteSeries.Indeterminate

/-! # The lower part of (Y² + 1)^D

Separate the leading power Y^(2D). The rest depends only on the
even powers below that degree, even across different presentations
of the coefficient algebra. -/

set_option autoImplicit false
set_option maxHeartbeats 1300000
set_option maxRecDepth 7400

namespace LeanProofs.IPRA.Algebra.FiniteSeries

open_ipra
open Coefficients
open LeanProofs.IPRA.Combinatorics.Binomial (binom)
open LeanProofs.IPRA.Combinatorics.BinomialIdentities (binom_self')

variable [Coefficients] {n : ℕ} {Γ : List (Fm PTm n)}

def shiftedSquare (q F R S Y : PTm n) :=
  coeffAdd q F (coeffPower q F R S Y two) (coeffUnit q F R S)
omit [Coefficients] in
ipra_subst shiftedSquare [subst_coeffAdd,subst_coeffPower,subst_coeffUnit]

def shiftedLower (q F R S Y D : PTm n) :=
  row q F R S (coeffPower q F R S Y two) (coeffUnit q F R S) D D
omit [Coefficients] in
ipra_subst shiftedLower [subst_row,subst_coeffPower,subst_coeffUnit]

/-- The leading power is independent of the second summand. -/
theorem square_sum_power (q F R S Y A D : PTm n)
    (hq : Γ ⊢[PRAAx] le two q) (hF : Γ ⊢[PRAAx] le one F)
    (hR : Γ ⊢[PRAAx] lt R (pw q F)) :
    Γ ⊢[PRAAx] coeffPower q F R S (coeffAdd q F (coeffPower q F R S Y two) A) D ≐
      coeffAdd q F (row q F R S (coeffPower q F R S Y two) A D D)
        (coeffPower q F R S Y (two*D)) := by
  have pos := le_trans Common.one_le_two hq
  refine (binomial _ _ _ _ _ _ _ hq hF hR).eqTrans ((row_succ _ _ _ _ _ _ _ _).eqTrans ?_)
  refine sum_congr _ _ (.eqRefl _) ?_
  unfold cell powerPair
  ipra_rw [binom_self',monus_self,coeff_power_zero,one_product _ _ _ _ _ _ pos]
    using [subst_coeffMul,subst_coeffPower,subst_coeffScale]
  exact (coeff_mul_comm _ _ _ _ _ _ pos hF).eqTrans
    ((coeff_power_unit _ _ _ _ _ _ hq hF hR).eqTrans (coeff_power_mul _ _ _ _ _ _ _ hq hF hR).eqSymm)

theorem shifted_square_power (q F R S Y D : PTm n)
    (hq : Γ ⊢[PRAAx] le two q) (hF : Γ ⊢[PRAAx] le one F)
    (hR : Γ ⊢[PRAAx] lt R (pw q F)) :
    Γ ⊢[PRAAx] coeffPower q F R S (shiftedSquare q F R S Y) D ≐
      coeffAdd q F (shiftedLower q F R S Y D) (coeffPower q F R S Y (two*D)) :=
  square_sum_power q F R S Y _ D hq hF hR

theorem shifted_cell (q F R S Y D i : PTm n)
    (hq : Γ ⊢[PRAAx] le two q) (hF : Γ ⊢[PRAAx] le one F)
    (hR : Γ ⊢[PRAAx] lt R (pw q F)) :
    Γ ⊢[PRAAx] cell q F R S (coeffPower q F R S Y two) (coeffUnit q F R S) D i ≐
      coeffScale q F (binom D i) (coeffPower q F R S Y (two*i)) := by
  unfold cell powerPair
  refine scalar_right_congr _ _ _ ?_
  refine (mul_pair_congr _ _ _ _ (.eqRefl _) (coeff_unit_power _ _ _ _ _ hq hF hR)).eqTrans ?_
  exact (coeff_mul_comm _ _ _ _ _ _ (le_trans Common.one_le_two hq) hF).eqTrans
    ((coeff_power_unit _ _ _ _ _ _ hq hF hR).eqTrans (coeff_power_mul _ _ _ _ _ _ _ hq hF hR).eqSymm)

def evenAgreement (q F R S r s Y y D : PTm n) :=
  Fm.all (lt (var 0) (Syn.shift D) ⟶
    coeffPower (Syn.shift q) (Syn.shift F) (Syn.shift R) (Syn.shift S) (Syn.shift Y) (two*var 0) ≐
    coeffPower (Syn.shift q) (Syn.shift F) (Syn.shift r) (Syn.shift s) (Syn.shift y) (two*var 0))
omit [Coefficients] in
ipra_subst evenAgreement [subst_coeffPower,Syn.subst_shift,Syn.shift_subst]

theorem shifted_row_congr (q F R S r s Y y D d : PTm n)
    (hq : Γ ⊢[PRAAx] le two q) (hF : Γ ⊢[PRAAx] le one F)
    (hR : Γ ⊢[PRAAx] lt R (pw q F)) (hr : Γ ⊢[PRAAx] lt r (pw q F))
    (low : Γ ⊢[PRAAx] evenAgreement q F R S r s Y y d) :
    Γ ⊢[PRAAx] row q F R S (coeffPower q F R S Y two) (coeffUnit q F R S) D d ≐
      row q F r s (coeffPower q F r s y two) (coeffUnit q F r s) D d := by
  unfold evenAgreement at low
  ipra_induct_upto d using [subst_row,subst_coeffPower,subst_coeffUnit]
  · exact (coeff_sum_zero _ _ _ _).eqTrans (coeff_sum_zero _ _ _ _).eqSymm
  · ipra_step [ih,hi] with [hq,hF,hR,hr] using [subst_row,subst_coeffPower,subst_coeffUnit,pw]
    refine (row_succ _ _ _ _ _ _ _ _).eqTrans (Prf.eqTrans ?_ (row_succ _ _ _ _ _ _ _ _).eqSymm)
    refine sum_congr _ _ ih ?_
    refine (shifted_cell _ _ _ _ _ _ _ hq hF hR).eqTrans
      (Prf.eqTrans ?_ (shifted_cell _ _ _ _ _ _ _ hq hF hr).eqSymm)
    exact scalar_right_congr _ _ _ (low.allOpen.wk2.impE hi)

#print axioms square_sum_power
#print axioms shifted_square_power
#print axioms shifted_cell
#print axioms shifted_row_congr

end LeanProofs.IPRA.Algebra.FiniteSeries
