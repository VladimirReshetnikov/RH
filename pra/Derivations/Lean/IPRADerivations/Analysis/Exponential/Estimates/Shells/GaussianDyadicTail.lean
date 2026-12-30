import IPRADerivations.Analysis.RationalArithmetic.FiniteSums.GaussianRationalFiniteSum
import IPRADerivations.Analysis.RationalArithmetic.Distances.MetricTactics
import IPRADerivations.Core.BoundedSums
import IPRADerivations.Core.InductTactics

/-! # A finite dyadic tail for Gaussian rationals

The first `k` terms of a tail starting at `2^(-R-1)` use at most
`(2^k - 1) / 2^(R+k)` of the radius. Only those terms need bounds. -/

set_option autoImplicit false
set_option maxHeartbeats 1400000
set_option maxRecDepth 27700

namespace LeanProofs.IPRA.Analysis.GaussianDyadicTail

open_ipra

open GaussianRationalFiniteSum (sum subst_sum)
open GaussianRationalMetric (bounded subst_bounded)
open GaussianRationalReciprocal (bound_congr)
open GaussianCoefficientNameBounds (bounded_radius_mono)
open MetricTactics (bounded_qzero bounded_sum_same)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def rows (t : PTm 2) (k R x : PTm n) : Fm PTm n :=
  .all (lt (var 0) (Syn.shift k) ⟶
    bounded (inst2 t (var 0) (Syn.shift x)) one (pw two (succ (Syn.shift R + var 0))))

ipra_subst rows [Syn.subst_shift,Syn.shift_subst,subst_bounded,subst_inst2,pw,subst_ap2,two]

private theorem budget_step (i : PTm n) :
    Γ ⊢[PRAAx] monus (pw two i) one * two + one ≐ monus (pw two (succ i)) one := by
  apply Prf.eqSymm
  apply Common.monus_of_eq
  exact (pw_succ two i).eqTrans
    ((congrMul (eq_add_of_le (pw_one_le Common.one_le_two i)) (.eqRefl _)).eqTrans (by ipra_ring))

private theorem step (t : PTm 2) (i R x : PTm n)
    (ih : Γ ⊢[PRAAx] bounded (sum t i x) (monus (pw two i) one) (pw two (R+i)))
    (h : Γ ⊢[PRAAx] bounded (inst2 t i x) one (pw two (succ (R+i)))) :
    Γ ⊢[PRAAx] bounded (sum t (succ i) x) (monus (pw two (succ i)) one) (pw two (R+succ i)) := by
  have hd := pw_one_le (Γ := Γ) Common.one_le_two (succ (R+i))
  have prev := bounded_radius_mono (sum t i x) (monus (pw two i) one) (pw two (R+i))
    (monus (pw two i) one * two) (pw two (succ (R+i))) (pw_one_le Common.one_le_two _) hd
    (le_congr (congrMul (.eqRefl _) (pw_succ two (R+i)).eqSymm) (by ipra_ring)
      (le_refl (monus (pw two i) one * (pw two (R+i) * two)))) ih
  exact bound_congr (GaussianRationalFiniteSum.sum_succ t i x).eqSymm (budget_step i)
    (congrAp2 powF (add_succ R i).eqSymm (.eqRefl _)) (bounded_sum_same hd prev h)

theorem partial_bound (t : PTm 2) (k R x : PTm n) (h : Γ ⊢[PRAAx] rows t k R x) :
    Γ ⊢[PRAAx] bounded (sum t k x) (monus (pw two k) one) (pw two (R+k)) := by
  ipra_induct_upto k (le_QF _ _) using [subst_sum,subst_bounded,pw,subst_ap2,two]
  · refine bound_congr (GaussianRationalFiniteSum.sum_zero t x).eqSymm (.eqRefl _) (.eqRefl _) ?_
    exact bounded_radius_mono _ zero one _ _ (le_refl one) (pw_one_le Common.one_le_two _)
      (le_congr (zero_mul _).eqSymm (.eqRefl _) (zero_le _)) bounded_qzero
  · exact step t (var 0) (Syn.shift R) (Syn.shift x) Prf.hyp1 h.atBoundedStep

/-- A bound independent of the finite cutoff, including the empty sum. -/
theorem tail_bound (t : PTm 2) (k R x : PTm n) (h : Γ ⊢[PRAAx] rows t k R x) :
    Γ ⊢[PRAAx] bounded (sum t k x) one (pw two R) := by
  refine bounded_radius_mono _ _ _ _ _ (pw_one_le Common.one_le_two (R+k))
    (pw_one_le Common.one_le_two R) ?_ (partial_bound t k R x h)
  exact le_congr (mul_comm _ _) ((pw_add two R k).eqSymm.eqTrans (one_mul _).eqSymm)
    (mul_le_mul_left (pw two R) (Common.monus_le_self (pw two k) one))

#print axioms partial_bound
#print axioms tail_bound

end LeanProofs.IPRA.Analysis.GaussianDyadicTail
