import IPRADerivations.Algebra.FiniteSeries.ScalarPowerExchange
import IPRADerivations.Algebra.FiniteSeries.SingleSlot
import IPRADerivations.Algebra.FiniteSeries.ScalarJets

/-! # A scalar power sum supported at one index -/

set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option maxRecDepth 8200

namespace LeanProofs.IPRA.Algebra.FiniteSeries

open_ipra
open Coefficients
open ModularCoefficients (coeff_scale_dvd)

variable [Coefficients] [ModularCoefficients] {n : ℕ} {Γ : List (Fm PTm n)}
  {q F m x j : PTm n} {c : PTm 2}

omit [ModularCoefficients] in
theorem scalar_power_length (c : PTm 2) (q F R S W x : PTm n) {m k : PTm n}
    (eq : Γ ⊢[PRAAx] m ≐ k) :
    Γ ⊢[PRAAx] scalarPowerSum c q F R S W m x ≐ scalarPowerSum c q F R S W k x := by
  ipra_rw [eq] using [subst_scalarPowerSum]

theorem empty_add_scale (F a A : PTm n) (hq : Γ ⊢[PRAAx] le one q) :
    Γ ⊢[PRAAx] coeffAdd q F (coeffZero q F) (coeffScale q F a A) ≐ coeffScale q F a A :=
  (sum_congr _ _ (coeff_scale_dvd _ _ _ _ hq (rem_zero _)).eqSymm (.eqRefl _)).eqTrans
    ((scalar_add_vec _ _ _ _ _ hq).eqSymm.eqTrans (scale_scalar_congr _ _ _ (zero_add _)))

theorem scalar_power_sum_zero (F R S W : PTm n) (hq : Γ ⊢[PRAAx] le one q)
    (zeroes : Γ ⊢[PRAAx] Fm.all (lt (var 0) (Syn.shift m) ⟶
      inst2 c (var 0) (Syn.shift x) ≐ zero)) :
    Γ ⊢[PRAAx] scalarPowerSum c q F R S W m x ≐ coeffZero q F := by
  refine fold_zero _ _ _ _ _ ?_
  ipra_enter [hi] with [hq] using [subst_productData]
  exact (scalar_power_body_at _ _ _ _ _ _ _ _).eqTrans
    ((scale_scalar_congr _ _ _ (zeroes.allOpen.wk.impE hi)).eqTrans
      (coeff_scale_dvd _ _ _ _ hq (rem_zero _)))

theorem scalar_power_delta (F R S W a : PTm n)
    (hq : Γ ⊢[PRAAx] le one q) (hj : Γ ⊢[PRAAx] lt j m)
    (row : Γ ⊢[PRAAx] Fm.all (lt (var 0) (Syn.shift m) ⟶
      inst2 c (var 0) (Syn.shift x) ≐ Syn.shift a * eqb (var 0) (Syn.shift j))) :
    Γ ⊢[PRAAx] scalarPowerSum c q F R S W m x ≐ coeffScale q F a (coeffPower q F R S W j) := by
  refine (fold_single_slot _ _ _ _ _ j hq hj ?_).eqTrans ?_
  · ipra_enter [hi,ne] with [hq] using [subst_productData]
    have off := eqb_of_ne (Prf.impI (ne.wk.impE (Prf.eqSymm .hyp0)))
    have term := (row.allOpen.wk2.impE hi).eqTrans ((congrMul (.eqRefl _) off).eqTrans (mul_zero _))
    exact (scalar_power_body_at _ _ _ _ _ _ _ _).eqTrans
      ((scale_scalar_congr _ _ _ term).eqTrans (coeff_scale_dvd _ _ _ _ hq (rem_zero _)))
  · have e : Γ ⊢[PRAAx] inst2 c j x ≐ a * eqb j j := by
      ipra_elim row at j with [hj] using [subst_inst2,eqb,subst_ap2]
    have term := e.eqTrans ((congrMul (.eqRefl _) (eqb_of_eq (.eqRefl j))).eqTrans (Common.mul_one_right _))
    have read := (scalar_power_body_at c q F R S W x j).eqTrans (scale_scalar_congr _ _ _ term)
    exact (sum_congr _ _ (.eqRefl _) read).eqTrans (empty_add_scale _ _ _ hq)

#print axioms scalar_power_length
#print axioms empty_add_scale
#print axioms scalar_power_sum_zero
#print axioms scalar_power_delta

end LeanProofs.IPRA.Algebra.FiniteSeries
