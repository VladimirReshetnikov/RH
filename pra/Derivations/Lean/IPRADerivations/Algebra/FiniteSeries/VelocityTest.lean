import IPRADerivations.Algebra.FiniteSeries.ScalarCoefficient

/-! # The last digit of a coefficient determined by a scalar input test

If p^m B = p² T_m, multiplying the input test by p removes its
auxiliary coefficient and leaves p^(k−1) B = 0. No division in the
coefficient ring is needed. -/

set_option autoImplicit false

namespace LeanProofs.IPRA.Algebra.FiniteSeries

open_ipra
open Coefficients
open LeanProofs.IPRA.Foundations.MasterCertificate (entry)
open LeanProofs.IPRA.DiophantineNumberTheory.Coprime (dvd_self')

variable [Coefficients] [ModularCoefficients] {n : ℕ} {Γ : List (Fm PTm n)}

theorem scalar_input_velocity (p k F m T C B : PTm n)
    (hp : Γ ⊢[PRAAx] le one p) (hm : Γ ⊢[PRAAx] lt m k)
    (test : Γ ⊢[PRAAx] scalarInputTest p k F m T C)
    (row : let q := pw p k
      Γ ⊢[PRAAx] coeffScale q F (pw p m) B ≐ coeffScale q F (pw p two) (entry T m)) :
    Γ ⊢[PRAAx] coeffScale (pw p k) F (pw p (pred k)) B ≐ coeffZero (pw p k) F := by
  let q := pw p k
  let j := monus k (succ m)
  have hq := pw_one_le hp k
  have hk : Γ ⊢[PRAAx] le one k := lt_of_le_of_lt (zero_le _) hm
  have exp : Γ ⊢[PRAAx] pred k ≐ j + m :=
    (congrPred ((eq_add_of_le hm).eqTrans (succ_add _ _))).eqTrans
      ((pred_succ _).eqTrans (add_comm _ _))
  have top := (congrAp2 powF exp (.eqRefl p)).eqTrans (pw_add _ _ _)
  have next := (congrAp2 powF (Common.monus_succ_of_lt hm) (.eqRefl p)).eqTrans (pw_succ _ _)
  have shift : Γ ⊢[PRAAx] pw p j * pw p two ≐ p * pw p (monus k m) := by
    ipra_rw [next,Common.pw_two]
    ipra_ring
  have full : Γ ⊢[PRAAx] p * pw p (pred k) ≐ q :=
    (mul_comm _ _).eqTrans ((pw_succ _ _).eqSymm.eqTrans
      (congrAp2 powF (Common.pos_of_one_le hk).eqSymm (.eqRefl _)))
  have vanish : Γ ⊢[PRAAx] coeffScale q F p (coeffScale q F (pw p (pred k)) C) ≐ coeffZero q F := by
    refine (scale_mul _ _ _ _ _ hq).eqTrans ?_
    exact ModularCoefficients.coeff_scale_dvd _ _ _ _ hq
      (dvd_congr full.eqSymm (dvd_self' (Common.pos_of_one_le hq)))
  have moved := (scalar_right_congr q F (pw p j) row).eqTrans (scale_mul _ _ _ _ _ hq)
  ipra_rw [scale_mul _ _ _ _ B hq,top.eqSymm,shift] at moved using [subst_coeffScale]
  refine moved.eqTrans ((scale_mul _ _ _ _ _ hq).eqSymm.eqTrans ?_)
  refine (zero_scalar _ _ _ _ hq).eqSymm.eqTrans ?_
  refine (sum_congr _ _ vanish.eqSymm (.eqRefl _)).eqTrans ((add_comm_vec _ _ _ _).eqTrans ?_)
  exact (scalar_sum_vec _ _ _ _ _ hq).eqSymm.eqTrans
    ((scalar_right_congr _ _ _ test).eqTrans (scalar_zero_vec _ _ _))

#print axioms scalar_input_velocity

end LeanProofs.IPRA.Algebra.FiniteSeries
