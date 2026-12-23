import IPRADerivations.Algebra.FiniteSeries.ScalarPowerCalculus

/-! # A single nonzero coefficient modulo the base

The scalar program may choose any representatives, including multiples
of q away from the support. -/

set_option autoImplicit false
set_option maxHeartbeats 440000

namespace LeanProofs.IPRA.Algebra.FiniteSeries

open_ipra
open Coefficients

variable [Coefficients] [ModularCoefficients] {n : ℕ} {Γ : List (Fm PTm n)}
  {q m x j : PTm n} {c : PTm 2}

private def spike : PTm 2 := fstT (var 1) * eqb (var 0) (sndT (var 1))

omit [Coefficients] [ModularCoefficients] in
private theorem spike_at (a j i : PTm n) :
    Γ ⊢[PRAAx] inst2 spike i (pairT a j) ≐ a * eqb i j := by
  ipra_eval [spike,eqb]

theorem scalar_power_delta_mod (F R S W a : PTm n)
    (hq : Γ ⊢[PRAAx] le one q) (hj : Γ ⊢[PRAAx] lt j m)
    (row : Γ ⊢[PRAAx] Fm.all (lt (var 0) (Syn.shift m) ⟶
      rem (inst2 c (var 0) (Syn.shift x)) (Syn.shift q) ≐
        rem (Syn.shift a * eqb (var 0) (Syn.shift j)) (Syn.shift q))) :
    Γ ⊢[PRAAx] scalarPowerSum c q F R S W m x ≐ coeffScale q F a (coeffPower q F R S W j) := by
  refine (scalar_power_sum_congr (g := spike) (y := pairT a j) F R S W hq ?_).eqTrans
    (scalar_power_delta F R S W a hq hj ?_)
  · ipra_enter [hi] using [subst_pairT]
    exact (row.allOpen.wk.impE hi).eqTrans (congrAp2 remF (spike_at _ _ _).eqSymm (.eqRefl _))
  · ipra_enter [_hi] using [subst_pairT]
    exact spike_at _ _ _

#print axioms scalar_power_delta_mod

end LeanProofs.IPRA.Algebra.FiniteSeries
