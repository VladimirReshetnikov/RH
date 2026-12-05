import IPRADerivations.AnalyticNumberTheory.GRH.Primes.Windows.PrimeRemainderZerothFiniteName

/-! The scheduled original finite zeroth samples form a fast name
for the real projection of the centered Euler first node. -/

set_option autoImplicit false
set_option maxHeartbeats 750000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.PrimeRemainderZerothFiniteRegularity

open_ipra
open LeanProofs.IPRA.Analysis
open GaussianCoefficientNameBounds (subst_unit unit unit_positive)
open GaussianEuclideanDistanceName (pointCN)
open GaussianNameEquivalence (crossEquivalent point_at_later)
open GaussianRationalDistanceOrder
  (distance_congr distance_from_later_observations distance_radius_mono distance_symmetric distance_triangle_same)
open GaussianRationalMetric (distanceBounded)
open PrimeRemainderZerothFiniteName
  (eulerData eulerF euler_reference_regular nameF outputIndex sample_against_euler source subst_source working)

variable {n : ℕ} {Γ : List (Fm PTm n)}

private theorem successor_mono {r s : PTm n} (h : Γ ⊢[PRAAx] le r s) :
    Γ ⊢[PRAAx] le (succ r) (succ s) :=
  le_congr (succ_eq_add_one r).eqSymm (succ_eq_add_one s).eqSymm (add_le_add_right one h)

private theorem working_mono {r s : PTm n} (h : Γ ⊢[PRAAx] le r s) :
    Γ ⊢[PRAAx] le (working r) (working s) := successor_mono (successor_mono h)

private theorem le_working (r : PTm n) : Γ ⊢[PRAAx] le r (working r) :=
  le_trans (le_succ_self r) (le_succ_self (succ r))

private theorem working_power (r : PTm n) :
    Γ ⊢[PRAAx] unit (working r) ≐ num 4*unit r :=
  ((pw_succ two (succ r)).eqTrans (congrMul (pw_succ two r) (.eqRefl two))).eqTrans
    (by unfold unit; ipra_ring)

private theorem lift_precision {r s : PTm n} (A B C : PTm n)
    (h : Γ ⊢[PRAAx] le r s)
    (near : Γ ⊢[PRAAx] distanceBounded A B C (unit s)) :
    Γ ⊢[PRAAx] distanceBounded A B C (unit r) :=
  distance_radius_mono _ _ _ _ _ _ (unit_positive s) (unit_positive r)
    (mul_le_mul_left C (pw_le_pw_exp (Common.one_le_succ one) h)) near

private theorem later_sample (r s x : PTm n)
    (h : Γ ⊢[PRAAx] source x) (hrs : Γ ⊢[PRAAx] le r s) :
    Γ ⊢[PRAAx] distanceBounded (ap2 nameF s x) (ap2 nameF r x) one (unit r) := by
  let R := working r
  let P := outputIndex r
  let Q := outputIndex s
  let X := eulerData x
  let A := ap2 nameF s x
  let B := ap2 nameF r x
  let C := ap2 eulerF Q X
  let D := ap2 eulerF P X
  have hU : Γ ⊢[PRAAx] le one (unit R) := unit_positive R
  have left : Γ ⊢[PRAAx] distanceBounded A C one (unit R) :=
    lift_precision _ _ _ (working_mono hrs) (sample_against_euler s x h)
  have right : Γ ⊢[PRAAx] distanceBounded D B one (unit R) :=
    distance_symmetric _ _ _ _ hU (sample_against_euler r x h)
  have hLater : Γ ⊢[PRAAx] le P Q := working_mono (working_mono hrs)
  have named := point_at_later eulerF X P Q (euler_reference_regular x h) hLater
  have half : Γ ⊢[PRAAx] le (two*unit R) (one*unit P) :=
    le_congr (.eqRefl _) ((working_power R).eqSymm.eqTrans (one_mul _).eqSymm)
      (mul_le_mul_right (unit R) (le_of_eq_add (d := two) (by ipra_ring)))
  have center : Γ ⊢[PRAAx] distanceBounded C D one (unit R) :=
    distance_radius_mono _ _ _ _ _ _ (unit_positive P) hU half named
  have all := distance_triangle_same _ _ _ _ _ _ hU
    (distance_triangle_same _ _ _ _ _ _ hU left center) right
  have payment : Γ ⊢[PRAAx] le ((one+one+one)*unit r) (one*unit R) :=
    le_congr (.eqRefl _) ((working_power r).eqSymm.eqTrans (one_mul _).eqSymm)
      (mul_le_mul_right (unit r) (le_of_eq_add (d := one) (by ipra_ring)))
  exact distance_radius_mono _ _ _ _ _ _ hU (unit_positive r) payment all

theorem finite_name_pointCN (x : PTm n) (h : Γ ⊢[PRAAx] source x) :
    Γ ⊢[PRAAx] pointCN nameF x := by
  ipra_enter [] with [valid := h] using [pointCN,subst_source]
  let X := Syn.shift (Syn.shift x)
  let r : PTm (n+2) := var 1
  let s : PTm (n+2) := var 0
  have near := distance_from_later_observations (ap2 nameF r X) (ap2 nameF s X) r s
    (later_sample r s X valid.wk Prf.hyp0) (later_sample s r X valid.wk Prf.hyp0)
  simpa only [X,r,s,Syn.shift,GaussianEuclideanPointDistance.unit,GaussianCoefficientNameBounds.unit] using near

theorem finite_name_equivalent (x : PTm n) (h : Γ ⊢[PRAAx] source x) :
    Γ ⊢[PRAAx] crossEquivalent nameF eulerF x (eulerData x) := by
  apply GaussianNameRingLaws.equivalent_of_envelope _ _ _ _ (num 3)
    (finite_name_pointCN x h) (euler_reference_regular x h)
  ipra_enter [] with [valid := h] using [GaussianValueNormalizerExtensionality.rawDiagonal,subst_source]
  let X := Syn.shift x
  let r : PTm (n+1) := var 0
  let E := eulerData X
  have hU : Γ.map Fm.shift ⊢[PRAAx] le one (unit r) := unit_positive r
  have left := lift_precision _ _ _ (le_working r) (sample_against_euler r X valid)
  have upper : Γ.map Fm.shift ⊢[PRAAx] le r (outputIndex r) :=
    le_trans (le_working r) (le_working (working r))
  have named := point_at_later eulerF E r (outputIndex r) (euler_reference_regular X valid) upper
  exact distance_congr (.eqRefl _) (.eqRefl _) (by ipra_ring) (.eqRefl _)
    (distance_triangle_same _ _ _ _ _ _ hU left named)

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.PrimeRemainderZerothFiniteRegularity
