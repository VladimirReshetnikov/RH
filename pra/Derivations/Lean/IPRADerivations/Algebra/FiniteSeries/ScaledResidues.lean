import IPRADerivations.Algebra.FiniteSeries.ResidueError
import IPRADerivations.Algebra.FiniteSeries.Folds

/-! For q = t p, a scalar acting on t times a coefficient may be
reduced modulo p. This requires no coordinate representation. -/

set_option autoImplicit false
set_option maxHeartbeats 870000

namespace LeanProofs.IPRA.Algebra.FiniteSeries

open_ipra
open Coefficients

variable [Coefficients] {n : ℕ} {Γ : List (Fm PTm n)} {q p t : PTm n}

theorem scaled_action_congr (F a A B : PTm n) (hq : Γ ⊢[PRAAx] le one q)
    (eq : Γ ⊢[PRAAx] coeffScale q F t A ≐ coeffScale q F t B) :
    Γ ⊢[PRAAx] coeffScale q F t (coeffScale q F a A) ≐ coeffScale q F t (coeffScale q F a B) :=
  (scale_interchange _ _ _ _ _ hq).eqTrans
    ((scalar_right_congr _ _ _ eq).eqTrans (scale_interchange _ _ _ _ _ hq))

theorem scaled_product_congr (F R S A B X Y : PTm n)
    (hq : Γ ⊢[PRAAx] le one q) (hF : Γ ⊢[PRAAx] le one F)
    (left : Γ ⊢[PRAAx] coeffScale q F t A ≐ coeffScale q F t X)
    (right : Γ ⊢[PRAAx] coeffScale q F t B ≐ coeffScale q F t Y) :
    Γ ⊢[PRAAx] coeffScale q F t (coeffMul q F R S A B) ≐
      coeffScale q F t (coeffMul q F R S X Y) := by
  refine (coeff_scalar_left _ _ _ _ _ _ _ hq).eqSymm.eqTrans ?_
  refine (mul_pair_congr _ _ _ _ left (.eqRefl _)).eqTrans ((coeff_scalar_left _ _ _ _ _ _ _ hq).eqTrans ?_)
  refine (coeff_scalar_right _ _ _ _ _ _ _ hq hF).eqSymm.eqTrans ?_
  exact (mul_pair_congr _ _ _ _ (.eqRefl _) right).eqTrans (coeff_scalar_right _ _ _ _ _ _ _ hq hF)

theorem scaled_sum_congr (F A B X Y : PTm n) (hq : Γ ⊢[PRAAx] le one q)
    (left : Γ ⊢[PRAAx] coeffScale q F t A ≐ coeffScale q F t X)
    (right : Γ ⊢[PRAAx] coeffScale q F t B ≐ coeffScale q F t Y) :
    Γ ⊢[PRAAx] coeffScale q F t (coeffAdd q F A B) ≐ coeffScale q F t (coeffAdd q F X Y) :=
  (scalar_sum_vec _ _ _ _ _ hq).eqTrans
    ((sum_congr _ _ left right).eqTrans (scalar_sum_vec _ _ _ _ _ hq).eqSymm)

variable [ModularCoefficients]

theorem scaled_residue (F a A : PTm n) (hq : Γ ⊢[PRAAx] le one q)
    (hp : Γ ⊢[PRAAx] le one p) (split : Γ ⊢[PRAAx] q ≐ t*p) :
    Γ ⊢[PRAAx] coeffScale q F t (coeffScale q F (rem a p) A) ≐
      coeffScale q F t (coeffScale q F a A) := by
  have eq := (div_mod_at (x := a) (Common.pos_of_one_le hp)).andE₁
  have z : Γ ⊢[PRAAx] coeffScale q F t (coeffScale q F (p * quo a p) A) ≐ coeffZero q F := by
    refine (scale_mul _ _ _ _ _ hq).eqTrans ?_
    ipra_rw [← mul_assoc,← split] using [subst_coeffScale]
    exact ModularCoefficients.coeff_scale_dvd _ _ _ _ hq
      (div_mod_unique_at (Common.pos_of_one_le hq) (add_zero _).eqSymm hq).andE₂
  refine .eqSymm ?_
  have add : Γ ⊢[PRAAx] coeffScale q F a A ≐
      coeffAdd q F (coeffScale q F (p * quo a p) A) (coeffScale q F (rem a p) A) := by
    refine Prf.eqTrans ?_ (scalar_add_vec _ _ _ _ _ hq)
    ipra_congr (coeffScale (var 0) (var 1) (var 2) (var 3) : PTm 4)
      with [.eqRefl q,.eqRefl F,eq,.eqRefl A]
  refine (scalar_right_congr _ _ _ add).eqTrans ((scalar_sum_vec _ _ _ _ _ hq).eqTrans ?_)
  exact (sum_congr _ _ z (.eqRefl _)).eqTrans (zero_scalar _ _ _ _ hq)

#print axioms scaled_action_congr
#print axioms scaled_product_congr
#print axioms scaled_sum_congr
#print axioms scaled_residue

end LeanProofs.IPRA.Algebra.FiniteSeries
