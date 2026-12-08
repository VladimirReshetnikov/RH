import IPRADerivations.Analysis.Stirling.Raabe.GaussianRaabeFormula
import IPRADerivations.Analysis.Stirling.Raabe.GaussianRaabeNamedRightSide

/-!
# Raabe quadrature at the actual observations of a positive named input

Freeze the original input at a certified precision, decode its exact
rational base, and use the original log-Gamma quadrature on its unit
interval. The same observation compares to the named right side using
the quantitative frozen comparison.
-/

set_option autoImplicit false
set_option maxHeartbeats 400000

namespace LeanProofs.IPRA.Analysis.GaussianRaabeNamedGrid

open_ipra
open GaussianCoefficientNameBounds (unit unit_positive)
open GaussianNamedInverseRate (rateNumerator rateDenominator denominator_positive rate_at)
open GaussianNameEquivalence (crossEquivalent cross_symm cross_trans)
open GaussianEuclideanDistanceName (pointCN)
open GaussianNamedGammaPositiveLower (source)
open GaussianRaabeNamedRightSide (cost numerator denominator)
open GaussianRaabePositiveComparison (value)
open GaussianRationalDistanceOrder (distance_congr distance_radius_mono distance_symmetric distance_triangle_same)
open GaussianRationalHorner (positive_product)
open GaussianRationalMetric (distanceBounded)

variable {n : ℕ} {Γ : List (Fm PTm n)}
local notation "𝔞" t:max => Groth.ι (IPRA.Q.mk Γ t)

private theorem match_observations (x y z p s q K C : PTm n)
    (hK : Γ ⊢[PRAAx] le one K)
    (hclock : Γ ⊢[PRAAx] le (unit (p+num 4)) (unit q))
    (hbase : Γ ⊢[PRAAx] le (C*unit (p+num 4)) K)
    (grid : Γ ⊢[PRAAx] distanceBounded x y (num 14) (unit (p+num 4)))
    (rhs : Γ ⊢[PRAAx] distanceBounded z y (rateNumerator C K s q) (rateDenominator K s q)) :
    Γ ⊢[PRAAx] distanceBounded x z (unit p+unit s) (unit p*unit s) := by
  let U := unit p
  let V := unit s
  let W := unit (p+num 4)
  have hw := unit_positive (Γ := Γ) (p+num 4)
  have hv := unit_positive (Γ := Γ) s
  have hwv := positive_product _ _ hw hv
  have rhden := denominator_positive K s q hK
  have room : Γ ⊢[PRAAx] le (num 16*U) W := le_congr (.eqRefl _)
    (((pw_add two p (num 4)).eqTrans (congrMul (.eqRefl U) (LeanProofs.IPRA.DiophantineNumberTheory.AperyMultibound.pw_num 2 4))).eqTrans
      (mul_comm _ _)).eqSymm (le_refl _)
  have left : Γ ⊢[PRAAx] distanceBounded x y (num 14*V) (W*V) :=
    distance_radius_mono _ _ _ _ _ _ hw hwv (le_of_eq_add (d := zero) (by ipra_ring)) grid
  have right : Γ ⊢[PRAAx] distanceBounded y z (two*V+W) (W*V) :=
    distance_radius_mono _ _ _ _ _ _ rhden hwv
      (by change Γ ⊢[PRAAx] le ((C*V*unit q+K*(V+unit q))*(W*V)) ((two*V+W)*(K*V*unit q))
          ipra_le 𝔞(V*V*unit q)*sl hbase+𝔞(V*V*K)*sl hclock)
      (distance_symmetric _ _ _ _ rhden rhs)
  have radius : Γ ⊢[PRAAx] le ((num 14*V+(two*V+W))*(U*V)) ((U+V)*(W*V)) := by ipra_le 𝔞(V*V)*sl room
  exact distance_radius_mono _ _ _ _ _ _ hwv (positive_product _ _ (unit_positive p) hv) radius
    (distance_triangle_same x y z _ _ _ hwv left right)


def data (x M : PTm n) : PTm n := pairT x M

ipra_subst data

def freezeClock (f : PR 2) (p x M : PTm n) : PTm n :=
  GaussianFastValueCut.exponent (cost f x M) (p+num 4)

def gridValue (f : PR 2) (p x M : PTm n) : PTm n :=
  let k := freezeClock f p x M
  value (p+num 4) (numerator f k x M) (denominator f k x M)

ipra_subst gridValue [freezeClock]

def nameF (f : PR 2) : PR 2 :=
  PTm.toPR (gridValue f (var 0) (fstT (var 1)) (sndT (var 1)) : PTm 2)

theorem base_at (f : PR 2) (p x M : PTm n) (hs : Γ ⊢[PRAAx] source f x M) :
    let k := freezeClock f p x M
    Γ ⊢[PRAAx] GaussianPositiveRationalLogarithm.fraction (numerator f k x M) (denominator f k x M) ≐
      ap2 f (k+GaussianNamedRightHalfPlane.threshold M) x :=
  GaussianRaabeNamedRightSide.fraction_at f (freezeClock f p x M) x M hs

theorem sample_at (f : PR 2) (p x M : PTm n) :
    Γ ⊢[PRAAx] ap2 (nameF f) p (data x M) ≐ gridValue f p x M := by
  have read := toPR_pair_eq (Γ := Γ) (gridValue f (var 0) (var 1) (var 2)) p x M
  rwa [subst_gridValue, subst_gridValue] at read

theorem frozen_grid_error (f : PR 2) (p s k x M w N : PTm n)
    (hs : Γ ⊢[PRAAx] source f x M) (hk : Γ ⊢[PRAAx] le (freezeClock f p x M) k)
    (mesh : Γ ⊢[PRAAx] le (GaussianRaabeCofinalSchedule.count (p+num 4)
      (numerator f k x M) (denominator f k x M)) N) :
    Γ ⊢[PRAAx] distanceBounded
      (GaussianRaabePositiveComparison.valueFor (p+num 4) N (numerator f k x M) (denominator f k x M))
      (ap2 (GaussianRaabeNamedRightSide.nameF f) s (GaussianRaabeNamedRightSide.data f x M w))
      (unit p+unit s) (unit p*unit s) := by
  let h := p+num 4
  let A := numerator f k x M
  let D := denominator f k x M
  let q := GaussianRaabeCofinalSchedule.clockFor h N A D
  let C := cost f x M
  exact match_observations (GaussianRaabePositiveComparison.valueFor h N A D)
    (ap2 GaussianRaabeRightSide.nameF q (GaussianRaabeRightSide.data A D w))
    (ap2 (GaussianRaabeNamedRightSide.nameF f) s (GaussianRaabeNamedRightSide.data f x M w))
    p s q (unit k) C (unit_positive k)
    (GaussianExponentialReference.unit_monotone (GaussianRaabeCofinalSchedule.clockFor_later h N A D))
    (le_trans (GaussianFastValueCut.query_budget C h) (GaussianExponentialReference.unit_monotone hk))
    (GaussianRaabePositiveComparison.observation_for h N A D w
      (GaussianRaabeNamedRightSide.frozen_source f k x M hs) mesh)
    (rate_at _ GaussianRaabeRightSide.nameF _ _ C (unit k) s q
      (GaussianRaabeNamedRightSide.frozen_rate f k x M w hs))

theorem independent_observations (f : PR 2) (p s x M w : PTm n) (hs : Γ ⊢[PRAAx] source f x M) :
    Γ ⊢[PRAAx] distanceBounded (ap2 (nameF f) p (data x M))
      (ap2 (GaussianRaabeNamedRightSide.nameF f) s (GaussianRaabeNamedRightSide.data f x M w))
      (unit p+unit s) (unit p*unit s) :=
  distance_congr (sample_at f p x M).eqSymm (.eqRefl _) (.eqRefl _) (.eqRefl _)
    (frozen_grid_error f p s (freezeClock f p x M) x M w _ hs (le_refl _) (le_refl _))

theorem equivalent (f : PR 2) (x M w : PTm n) (hs : Γ ⊢[PRAAx] source f x M) :
    Γ ⊢[PRAAx] crossEquivalent (nameF f) (GaussianRaabeNamedRightSide.nameF f)
      (data x M) (GaussianRaabeNamedRightSide.data f x M w) := by
  ipra_enter with [guard := hs] using [GaussianNamedGammaPositiveLower.subst_source]
  simpa only [crossEquivalent, Syn.shift, subst_data, GaussianRaabeNamedRightSide.subst_data] using
    independent_observations f (var 1) (var 0) (Syn.shift (Syn.shift x)) (Syn.shift (Syn.shift M)) (Syn.shift (Syn.shift w)) guard

theorem regular (f : PR 2) (x M : PTm n) (hs : Γ ⊢[PRAAx] source f x M) :
    Γ ⊢[PRAAx] pointCN (nameF f) (data x M) :=
  let e := equivalent f x M zero hs
  cross_trans _ _ (nameF f) (data x M) _ (data x M) e (cross_symm _ _ (data x M) _ e)

theorem actual_Raabe_named_frozen_grid_formula_closed (f : PR 2) :
    ([] : List (Fm PTm 0)) ⊢[PRAAx] univ 3
      (source f (var 0) (var 1) ⟶ crossEquivalent (nameF f) (GaussianRaabeNamedRightSide.nameF f)
        (data (var 0) (var 1)) (GaussianRaabeNamedRightSide.data f (var 0) (var 1) (var 2))) :=
  closeUniv 3 (.impI (equivalent f _ _ _ Prf.hyp0))

end LeanProofs.IPRA.Analysis.GaussianRaabeNamedGrid
