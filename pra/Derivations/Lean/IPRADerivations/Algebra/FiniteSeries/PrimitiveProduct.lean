import IPRADerivations.Algebra.FiniteSeries.PowerSeparator
import IPRADerivations.Algebra.FiniteSeries.SeedProjection

/-! # Separating all powers of a root with composite period

For a period a*b, test the b-th power up to a and the a-th power
up to b. Dividing the exponent by a selects the test. The factors
may have common divisors. -/

set_option autoImplicit false
set_option maxHeartbeats 1600000
set_option maxRecDepth 7400

namespace LeanProofs.IPRA.Algebra.FiniteSeries

open_ipra
open Coefficients

variable [Coefficients] {n : ℕ} {Γ : List (Fm PTm n)}

theorem primitive_residue_at (p k F R S Z m i : PTm n)
    (gen : Γ ⊢[PRAAx] primitiveResidue p k F R S Z m)
    (hi : Γ ⊢[PRAAx] lt i m) (ne : Γ ⊢[PRAAx] neg (i ≐ zero)) :
    Γ ⊢[PRAAx] separationError p k F R S (coeffPower (pw p k) F R S Z i) := by
  unfold primitiveResidue at gen
  ipra_elim gen at i with [hi,ne] using [subst_separationError,subst_coeffPower,neg,pw]

theorem primitive_residue_off_period (p k F R S Z m i : PTm n)
    (hm : Γ ⊢[PRAAx] le one m)
    (period : Γ ⊢[PRAAx] coeffPower (pw p k) F R S Z m ≐ coeffUnit (pw p k) F R S)
    (gen : Γ ⊢[PRAAx] primitiveResidue p k F R S Z m)
    (ne : Γ ⊢[PRAAx] neg (rem i m ≐ zero)) :
    Γ ⊢[PRAAx] separationError p k F R S (coeffPower (pw p k) F R S Z i) := by
  ipra_rw [root_power_rem _ _ _ _ _ _ i period] using [subst_separationError]
  exact primitive_residue_at _ _ _ _ _ _ _ _ gen
    (div_mod_at (Common.pos_of_one_le hm)).andE₂ ne

variable [ModularCoefficients]

theorem primitive_residue_of_power (p k F R S Z m j : PTm n)
    (hp : Γ ⊢[PRAAx] le two p) (hk : Γ ⊢[PRAAx] le one k)
    (hF : Γ ⊢[PRAAx] le one F) (hR : Γ ⊢[PRAAx] lt R (pw (pw p k) F))
    (gen : Γ ⊢[PRAAx] primitiveResidue p k F R S (coeffPower (pw p k) F R S Z j) m) :
    Γ ⊢[PRAAx] primitiveResidue p k F R S Z m := by
  unfold primitiveResidue
  ipra_enter [hi,ne] with [hp,hk,hF,hR,gen] using [pw,subst_primitiveResidue,subst_coeffPower]
  ipra_scope i sh Δ shifting [Z,j]
  have hq := le_trans hp (le_base_pw hk)
  refine separation_error_of_power _ _ _ _ _ _ j' hp hk hF hR ?_
  ipra_rw [coeff_power_commute _ _ _ _ Z' i j' hq hF hR] using [subst_separationError]
  exact primitive_residue_at _ _ _ _ _ _ _ _ gen hi ne

theorem primitive_residue_product (p k F R S Z a b : PTm n)
    (hp : Γ ⊢[PRAAx] le two p) (hk : Γ ⊢[PRAAx] le one k)
    (hF : Γ ⊢[PRAAx] le one F) (hR : Γ ⊢[PRAAx] lt R (pw (pw p k) F))
    (ha : Γ ⊢[PRAAx] le one a)
    (period : Γ ⊢[PRAAx] coeffPower (pw p k) F R S Z (a*b) ≐ coeffUnit (pw p k) F R S)
    (left : Γ ⊢[PRAAx] primitiveResidue p k F R S (coeffPower (pw p k) F R S Z b) a)
    (right : Γ ⊢[PRAAx] primitiveResidue p k F R S (coeffPower (pw p k) F R S Z a) b) :
    Γ ⊢[PRAAx] primitiveResidue p k F R S Z (a*b) := by
  have hq := le_trans hp (le_base_pw hk)
  have cycle := (coeff_power_mul _ _ _ _ Z b a hq hF hR).eqSymm.eqTrans
    ((coeff_power_congr _ _ _ _ (.eqRefl _) (mul_comm b a)).eqTrans period)
  unfold primitiveResidue
  ipra_enter [hi,ne] with [hp,hk,hF,hR,ha,cycle,left,right]
    using [pw,subst_primitiveResidue,subst_coeffPower,subst_coeffUnit]
  ipra_scope i sh Δ shifting [p,k,F,R,S,Z,a,b]
  ipra_cases (eq_or_ne (rem i a') zero) as [hit,off] with [hp,hk,hF,hR,ha,hi,ne,cycle,left,right]
  · have pos := Common.pos_of_one_le ha
    have idx := (div_mod_at (x := i) pos).andE₁.eqTrans
      ((congrAdd (.eqRefl _) hit).eqTrans (add_zero _))
    have nz : _ ⊢[PRAAx] neg (quo i a' ≐ zero) :=
      .impI (ne.wk.impE (idx.wk.eqTrans ((congrMul (.eqRefl _) .hyp0).eqTrans (mul_zero _))))
    ipra_rw [idx,coeff_power_mul _ _ _ _ _ _ _ (le_trans hp (le_base_pw hk)) hF hR]
      using [subst_separationError,subst_coeffPower]
    exact primitive_residue_at _ _ _ _ _ _ _ _ right (Division.quo_lt_of_lt_mul pos hi) nz
  · have hq := le_trans hp (le_base_pw hk)
    refine separation_error_of_power _ _ _ _ _ _ b' hp hk hF hR ?_
    ipra_rw [coeff_power_commute _ _ _ _ Z' i b' hq hF hR] using [subst_separationError]
    exact primitive_residue_off_period _ _ _ _ _ _ _ _ ha cycle left off

#print axioms primitive_residue_at
#print axioms primitive_residue_off_period
#print axioms primitive_residue_of_power
#print axioms primitive_residue_product

end LeanProofs.IPRA.Algebra.FiniteSeries
