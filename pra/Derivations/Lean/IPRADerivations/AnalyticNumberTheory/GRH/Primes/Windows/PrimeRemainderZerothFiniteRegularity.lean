import IPRADerivations.AnalyticNumberTheory.GRH.Primes.Windows.PrimeRemainderZerothFiniteName

/-! The scheduled original finite zeroth samples form a fast name
for the real projection of the centered Euler first node. -/

set_option autoImplicit false
set_option maxHeartbeats 750000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.PrimeRemainderZerothFiniteRegularity

open_ipra
open LeanProofs.IPRA.Analysis
open GaussianCoefficientNameBounds (unit unit_positive)
open GaussianEuclideanDistanceName (pointCN)
open GaussianNameEquivalence (crossEquivalent point_at_later)
open GaussianRationalDistanceOrder
  (distance_congr distance_from_later_observations distance_radius_mono distance_symmetric distance_triangle_same)
open GaussianRationalMetric (distanceBounded)
open PrimeRemainderZerothFiniteName
  (eulerData eulerF euler_reference_regular nameF outputIndex sample_against_euler source subst_source working)

variable {n : ℕ} {Γ : List (Fm PTm n)}

private theorem working_mono {r s : PTm n} (h : Γ ⊢[PRAAx] le r s) :
    Γ ⊢[PRAAx] le (working r) (working s) :=
  le_congr (succ_eq_add_one (succ r)).eqSymm (succ_eq_add_one (succ s)).eqSymm
    (add_le_add_right one (le_congr (succ_eq_add_one r).eqSymm (succ_eq_add_one s).eqSymm (add_le_add_right one h)))

private theorem working_power (r : PTm n) :
    Γ ⊢[PRAAx] unit (working r) ≐ num 4*unit r :=
  ((pw_succ two (succ r)).eqTrans (congrMul (pw_succ two r) (.eqRefl two))).eqTrans
    (by unfold unit; ipra_ring)

private theorem lift_precision {r s : PTm n} (A B C : PTm n)
    (h : Γ ⊢[PRAAx] le r s) (near : Γ ⊢[PRAAx] distanceBounded A B C (unit s)) :
    Γ ⊢[PRAAx] distanceBounded A B C (unit r) :=
  distance_radius_mono _ _ _ _ _ _ (unit_positive s) (unit_positive r)
    (mul_le_mul_left C (pw_le_pw_exp (Common.one_le_succ one) h)) near

private theorem later_sample (r s x : PTm n)
    (h : Γ ⊢[PRAAx] source x) (hrs : Γ ⊢[PRAAx] le r s) :
    Γ ⊢[PRAAx] distanceBounded (ap2 nameF s x) (ap2 nameF r x) one (unit r) := by
  let R := working r
  have hU := unit_positive (Γ := Γ) R
  have left := lift_precision _ _ _ (working_mono hrs) (sample_against_euler s x h)
  have right := distance_symmetric _ _ _ _ hU (sample_against_euler r x h)
  have center := distance_radius_mono _ _ _ _ _ _ (unit_positive (outputIndex r)) hU
    (le_congr (.eqRefl _) ((working_power R).eqSymm.eqTrans (one_mul _).eqSymm)
      (mul_le_mul_right (unit R) (le_of_eq_add (d := two) (by ipra_ring))))
    (point_at_later eulerF (eulerData x) (outputIndex r) (outputIndex s)
      (euler_reference_regular x h) (working_mono (working_mono hrs)))
  exact distance_radius_mono _ _ _ _ _ _ hU (unit_positive r)
    (le_congr (.eqRefl _) ((working_power r).eqSymm.eqTrans (one_mul _).eqSymm)
      (mul_le_mul_right (unit r) (le_of_eq_add (d := one) (by ipra_ring))))
    (distance_triangle_same _ _ _ _ _ _ hU (distance_triangle_same _ _ _ _ _ _ hU left center) right)

theorem finite_name_pointCN (x : PTm n) (h : Γ ⊢[PRAAx] source x) :
    Γ ⊢[PRAAx] pointCN nameF x := by
  ipra_enter [] with [valid := h] using [pointCN,subst_source]
  simpa only [Syn.shift,GaussianEuclideanPointDistance.unit,GaussianCoefficientNameBounds.unit] using
    distance_from_later_observations (ap2 nameF (var 1) (Syn.shift (Syn.shift x)))
      (ap2 nameF (var 0) (Syn.shift (Syn.shift x))) (var 1) (var 0)
      (later_sample _ _ _ valid.wk Prf.hyp0) (later_sample _ _ _ valid.wk Prf.hyp0)

theorem finite_name_equivalent (x : PTm n) (h : Γ ⊢[PRAAx] source x) :
    Γ ⊢[PRAAx] crossEquivalent nameF eulerF x (eulerData x) := by
  apply GaussianNameRingLaws.equivalent_of_envelope _ _ _ _ (num 3)
    (finite_name_pointCN x h) (euler_reference_regular x h)
  ipra_enter [] with [valid := h] using [GaussianValueNormalizerExtensionality.rawDiagonal,subst_source]
  exact distance_congr (.eqRefl _) (.eqRefl _) (by ipra_ring) (.eqRefl _)
    (distance_triangle_same _ _ _ _ _ _ (unit_positive (var 0))
      (lift_precision _ _ _ (le_trans (le_succ_self _) (le_succ_self _))
        (sample_against_euler (var 0) (Syn.shift x) valid))
      (point_at_later eulerF (eulerData (Syn.shift x)) (var 0) (outputIndex (var 0))
        (euler_reference_regular (Syn.shift x) valid)
        (le_trans (le_trans (le_succ_self _) (le_succ_self _)) (le_trans (le_succ_self _) (le_succ_self _)))))

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.PrimeRemainderZerothFiniteRegularity
