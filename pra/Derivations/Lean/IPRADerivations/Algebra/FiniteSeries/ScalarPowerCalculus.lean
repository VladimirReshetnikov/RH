import IPRADerivations.Algebra.FiniteSeries.ScalarPowerDelta
import IPRADerivations.Algebra.FiniteSeries.PrimeScalar

/-! # Linear operations on scalar power sums

All sums use the given scalar programs up to the specified length.
Only the residues of the scalar outputs matter in a modular algebra. -/

set_option autoImplicit false
set_option maxHeartbeats 1400000
set_option maxRecDepth 8400

namespace LeanProofs.IPRA.Algebra.FiniteSeries

open_ipra
open Coefficients

variable [Coefficients] {n : ℕ} {Γ : List (Fm PTm n)}
  {q F R S W m a b x y z j : PTm n} {f g h : PTm 2}

theorem scalar_power_add (F R S W : PTm n) (hq : Γ ⊢[PRAAx] le one q)
    (rows : Γ ⊢[PRAAx] Fm.all (lt (var 0) (Syn.shift m) ⟶
      inst2 h (var 0) (Syn.shift z) ≐
        inst2 f (var 0) (Syn.shift x) + inst2 g (var 0) (Syn.shift y))) :
    Γ ⊢[PRAAx] scalarPowerSum h q F R S W m z ≐
      coeffAdd q F (scalarPowerSum f q F R S W m x) (scalarPowerSum g q F R S W m y) := by
  refine fold_add _ _ _ _ _ _ _ _ _ hq ?_
  ipra_enter [hi] with [hq] using [subst_productData]
  have e := rows.allOpen.wk.impE hi
  refine (scalar_power_body_at _ _ _ _ _ _ _ _).eqTrans ?_
  refine (scale_scalar_congr _ _ _ e).eqTrans ((scalar_add_vec _ _ _ _ _ hq).eqTrans ?_)
  exact sum_congr _ _ (scalar_power_body_at _ _ _ _ _ _ _ _).eqSymm
    (scalar_power_body_at _ _ _ _ _ _ _ _).eqSymm

theorem scalar_power_scale (F R S W : PTm n) (hq : Γ ⊢[PRAAx] le one q)
    (rows : Γ ⊢[PRAAx] Fm.all (lt (var 0) (Syn.shift m) ⟶
      Syn.shift a * inst2 f (var 0) (Syn.shift x) ≐ inst2 g (var 0) (Syn.shift y))) :
    Γ ⊢[PRAAx] coeffScale q F a (scalarPowerSum f q F R S W m x) ≐
      scalarPowerSum g q F R S W m y := by
  refine fold_scale _ _ _ _ _ _ _ _ hq ?_
  ipra_enter [hi] with [hq] using [subst_productData]
  have e := rows.allOpen.wk.impE hi
  refine (scalar_right_congr _ _ _ (scalar_power_body_at _ _ _ _ _ _ _ _)).eqTrans ?_
  exact (scale_mul _ _ _ _ _ hq).eqTrans ((scale_scalar_congr _ _ _ e).eqTrans
    (scalar_power_body_at _ _ _ _ _ _ _ _).eqSymm)

theorem scalar_power_normal (f : PTm 2) (F R S W m x : PTm n) (hq : Γ ⊢[PRAAx] le one q) :
    Γ ⊢[PRAAx] coeffScale q F one (scalarPowerSum f q F R S W m x) ≐
      scalarPowerSum f q F R S W m x := by
  apply scalar_power_scale _ _ _ _ hq
  ipra_enter [_hi]
  exact one_mul _

theorem power_normal (S W j : PTm n)
    (hq : Γ ⊢[PRAAx] le two q) (hF : Γ ⊢[PRAAx] le one F) (hR : Γ ⊢[PRAAx] lt R (pw q F)) :
    Γ ⊢[PRAAx] coeffScale q F one (coeffPower q F R S W j) ≐ coeffPower q F R S W j := by
  have e := (coeff_power_congr q F R S (.eqRefl W) (add_zero j).eqSymm).eqTrans
    (coeff_power_add _ _ _ _ _ _ _ hq hF hR)
  exact (scalar_right_congr _ _ _ e).eqTrans
    ((one_product _ _ _ _ _ _ (le_trans Common.one_le_two hq)).eqTrans e.eqSymm)

variable [ModularCoefficients]

theorem scale_rem_congr (F A : PTm n) (hq : Γ ⊢[PRAAx] le one q)
    (e : Γ ⊢[PRAAx] rem a q ≐ rem b q) :
    Γ ⊢[PRAAx] coeffScale q F a A ≐ coeffScale q F b A :=
  (coeff_scale_rem _ _ _ _ hq).eqTrans
    ((scale_scalar_congr _ _ _ e).eqTrans (coeff_scale_rem _ _ _ _ hq).eqSymm)

theorem scalar_power_sum_congr (F R S W : PTm n) (hq : Γ ⊢[PRAAx] le one q)
    (rows : Γ ⊢[PRAAx] Fm.all (lt (var 0) (Syn.shift m) ⟶
      rem (inst2 f (var 0) (Syn.shift x)) (Syn.shift q) ≐
        rem (inst2 g (var 0) (Syn.shift y)) (Syn.shift q))) :
    Γ ⊢[PRAAx] scalarPowerSum f q F R S W m x ≐ scalarPowerSum g q F R S W m y := by
  refine fold_congr _ _ _ _ _ _ _ ?_
  ipra_enter [hi] with [hq] using [subst_productData]
  exact (scalar_power_body_at _ _ _ _ _ _ _ _).eqTrans
    ((scale_rem_congr _ _ hq (rows.allOpen.wk.impE hi)).eqTrans
      (scalar_power_body_at _ _ _ _ _ _ _ _).eqSymm)

theorem cancel_unit_scale {X Y : PTm n} (hq : Γ ⊢[PRAAx] le one q)
    (inv : Γ ⊢[PRAAx] rem (b*a) q ≐ one)
    (hx : Γ ⊢[PRAAx] coeffScale q F one X ≐ X)
    (hy : Γ ⊢[PRAAx] coeffScale q F one Y ≐ Y)
    (e : Γ ⊢[PRAAx] coeffScale q F a X ≐ coeffScale q F a Y) :
    Γ ⊢[PRAAx] X ≐ Y := by
  have left (A : PTm n) : Γ ⊢[PRAAx] coeffScale q F b (coeffScale q F a A) ≐ coeffScale q F one A :=
    (scale_mul _ _ _ _ _ hq).eqTrans ((coeff_scale_rem _ _ _ _ hq).eqTrans (scale_scalar_congr _ _ _ inv))
  exact hx.eqSymm.eqTrans ((left X).eqSymm.eqTrans
    ((scalar_right_congr _ _ b e).eqTrans ((left Y).eqTrans hy)))

#print axioms scalar_power_add
#print axioms scalar_power_scale
#print axioms scalar_power_normal
#print axioms power_normal
#print axioms scale_rem_congr
#print axioms scalar_power_sum_congr
#print axioms cancel_unit_scale

end LeanProofs.IPRA.Algebra.FiniteSeries
