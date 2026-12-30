import IPRADerivations.Analysis.Exponential.Estimates.Shells.GaussianShellSuffix

/-! # A fast name from a geometric bound on the shells

The observation at p sums the first R+p+2 shells. A later observation
changes the prefix by at most half the tolerance and adds new shells
of total size at most the other half. Both clocks are independent of x. -/

set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option maxRecDepth 27700

namespace LeanProofs.IPRA.Analysis.GaussianShellSeries

open_ipra

open GaussianCoefficientNameBounds (unit unit_positive)
open GaussianEuclideanDistanceName (pointCN)
open GaussianNamedFiniteProductFamily (regularRows)
open GaussianNamedFiniteSumFamily (finite)
open GaussianRationalDistanceOrder (distance_congr distance_from_later_observations
  distance_radius_mono distance_triangle_same)
open GaussianRationalMetric (distanceBounded)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def regularShells (f : PR 2) (t : PTm 2) (x : PTm n) : Fm PTm n :=
  .all (pointCN f (inst2 t (var 0) (Syn.shift x)))

def data (R x : PTm n) := pairT R x
def observe (f : PR 2) (t : PTm 2) (R p x : PTm n) := finite f t (tick R p) (cut R p) x
def nameF (f : PR 2) (t : PTm 2) : PR 2 :=
  PTm.toPR (observe f t (fstT (var 1)) (var 0) (sndT (var 1)) : PTm 2)

ipra_subst regularShells [Syn.subst_shift,Syn.shift_subst]
ipra_subst data
ipra_subst observe [finite]

theorem sample_at (f : PR 2) (t : PTm 2) (R p x : PTm n) :
    Γ ⊢[PRAAx] ap2 (nameF f t) p (data R x) ≐ observe f t R p x := by
  simpa [nameF,data] using
    (toPR_pair_eq (Γ := Γ) (observe f t (var 1) (var 0) (var 2)) p R x)

theorem regular_prefix (f : PR 2) (t : PTm 2) (x N : PTm n)
    (h : Γ ⊢[PRAAx] regularShells f t x) : Γ ⊢[PRAAx] regularRows f t N x :=
  .allI (.impI h.allOpen.wk)

theorem ordered (f : PR 2) (t : PTm 2) (R p q x : PTm n)
    (hpq : Γ ⊢[PRAAx] le p q) (hr : Γ ⊢[PRAAx] regularShells f t x)
    (h : Γ ⊢[PRAAx] tail f t R x) :
    Γ ⊢[PRAAx] distanceBounded (ap2 (nameF f t) q (data R x))
      (ap2 (nameF f t) p (data R x)) one (unit p) := by
  have gap := distance_triangle_same _ _ _ _ _ _ (unit_positive (succ p))
    (suffix_distance f t R p q x hpq h)
    (prefix_distance f t R p q x hpq (regular_prefix f t x _ hr))
  exact distance_congr (sample_at _ _ _ _ _).eqSymm (sample_at _ _ _ _ _).eqSymm
    (.eqRefl _) (.eqRefl _) (distance_radius_mono _ _ _ _ _ _
      (unit_positive _) (unit_positive _) (le_congr (by ipra_ring)
        ((pw_succ two p).eqSymm.eqTrans (one_mul _).eqSymm) (le_refl (unit p * two))) gap)

theorem regular (f : PR 2) (t : PTm 2) (R x : PTm n)
    (hr : Γ ⊢[PRAAx] regularShells f t x) (h : Γ ⊢[PRAAx] tail f t R x) :
    Γ ⊢[PRAAx] pointCN (nameF f t) (data R x) := by
  ipra_enter with [hrs := hr, hs := h]
  let sh (v : PTm n) := Syn.shift (Syn.shift v)
  simpa only [pointCN,Syn.shift,sh,subst_data,GaussianEuclideanPointDistance.unit,unit] using
    distance_from_later_observations _ _ (var 1) (var 0)
      (ordered f t (sh R) _ _ (sh x) Prf.hyp0 hrs.wk hs.wk)
      (ordered f t (sh R) _ _ (sh x) Prf.hyp0 hrs.wk hs.wk)

theorem regular_closed (f : PR 2) (t : PTm 2) : ([] : List (Fm PTm 0)) ⊢[PRAAx] univ 2
    (regularShells f t (var 1) ⟶ tail f t (var 0) (var 1) ⟶
      pointCN (nameF f t) (data (var 0) (var 1))) :=
  closeUniv 2 (.impI (.impI (regular f t _ _ Prf.hyp1 Prf.hyp0)))

#print axioms sample_at
#print axioms regular_prefix
#print axioms ordered
#print axioms regular
#print axioms regular_closed

end LeanProofs.IPRA.Analysis.GaussianShellSeries
