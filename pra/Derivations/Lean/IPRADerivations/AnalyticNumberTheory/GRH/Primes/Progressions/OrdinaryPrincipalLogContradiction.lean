import IPRADerivations.Analysis.Logarithm.PositiveAxis.Bounds.DyadicLogBound
import IPRADerivations.Analysis.RationalArithmetic.FiniteSums.RationalIdentities.RationalSumConstants
import IPRADerivations.Analysis.RationalArithmetic.Distances.MetricTactics

/-! A principal log sample with a dyadic pole lower bound cannot be
bounded by a fixed natural radius. -/

set_option autoImplicit false

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.OrdinaryPrincipalLogContradiction

open_ipra
open LeanProofs.IPRA.Analysis
open CountedDiskDyadicLog (scaled logTwo logTwo_lower)
open GaussianRationalMetric (bounded comparison_of_cleared comparison_to_cleared)
open GaussianRationalHorner (qzero scalar_congr)
open GaussianEuclideanDistanceName (fraction fraction_represents)
open GaussianCoefficientNameBounds (unit unit_positive)
open RationalArgmin (rationalLE rationalLE_congr transitive)
open RationalArithmetic (add multiply represents)
open RationalRepresentations (represents_add represents_multiply)
open RationalValueBounds (upper_of_radius)
open RationalConvexEndpointBudget (order_of_upper)

variable {n : ℕ} {Γ : List (Fm PTm n)}

private theorem bounded_real (w A : PTm n) (h : Γ ⊢[PRAAx] bounded w A one) :
    Γ ⊢[PRAAx] rationalLE (fstT w) (fraction A one) := by
  let z := fstT (qzero : PTm n)
  let u := add z (fraction A one)
  have radius := GaussianNamedPositiveExponentialOrder.scalar_coordinate_distance w qzero A one (le_refl one)
    (MetricTactics.distance_zero_of_bounded (le_refl one) h)
  have c := order_of_upper _ _ _ _ (le_refl one) (upper_of_radius _ _ _ _ radius)
  have rep : Γ ⊢[PRAAx] represents u (ZT.ofNat A) one :=
    scalar_congr (.eqRefl _) (by apply ZT.derive; simp only [ZT.toZ_add, ZT.toZ_mul, ZT.toZ_ofNat]; ipra_simps; ring)
      (one_mul one)
      (represents_add z (fraction A one) _ _ one one
        (RationalGaussianRealPart.real_zero_represents one) (fraction_represents A one (le_refl one)))
  exact transitive c (comparison_of_cleared _ _ _ _ _ _ (le_refl one) (le_refl one)
    rep (fraction_represents A one (le_refl one)) (le_congr (one_mul A).eqSymm (Common.mul_one_right A).eqSymm (le_refl A)))

private theorem scaled_log_two_floor (p m : PTm n) :
    Γ ⊢[PRAAx] rationalLE (fraction m one) (scaled (two*m) (logTwo p)) := by
  let E := fraction (two*m) one
  let H : PTm n := fraction one two
  have hH : Γ ⊢[PRAAx] le one (two : PTm n) := Common.one_le_two
  have hE := fraction_represents (Γ := Γ) (two*m) one (le_refl one)
  have rep : Γ ⊢[PRAAx] represents (multiply E H) (ZT.ofNat (two*m)) two :=
    scalar_congr (.eqRefl _) (by apply ZT.derive; simp only [ZT.toZ_mul, ZT.toZ_ofNat]; ipra_simps; ring)
      (one_mul two) (represents_multiply E H _ _ one two hE (fraction_represents one two hH))
  have base := comparison_of_cleared (fraction m one) (multiply E H) m (two*m) one two (le_refl one) hH
    (fraction_represents m one (le_refl one)) rep (le_congr (.eqRefl _) (Common.mul_one_right _).eqSymm (le_refl _))
  have pos := GaussianRationalL1.nonnegative_of_representation E (two*m) one (le_refl one) hE
  exact transitive base (RationalArithmetic.multiply_monotone E H (logTwo p) pos (logTwo_lower p))

/-- The paid dyadic comparison forces `m ≤ A+4` if the original log
sample has norm at most `A` and the observation is sufficiently late. -/
theorem pole_vs_bound (p m w A : PTm n)
    (hp : Γ ⊢[PRAAx] le (succ m) (unit p))
    (hlower : Γ ⊢[PRAAx] rationalLE (scaled (two*m) (logTwo p))
      (add (fstT w) (fraction (num 4+num 4*m) (unit p))))
    (hcap : Γ ⊢[PRAAx] bounded w A one) : Γ ⊢[PRAAx] le m (A+num 4) := by
  let U := unit p
  have err : Γ ⊢[PRAAx] rationalLE (fraction (num 4+num 4*m) U) (fraction (num 4) one) :=
    comparison_of_cleared _ _ _ _ _ _ (unit_positive p) (le_refl one)
      (fraction_represents _ _ (unit_positive p)) (fraction_represents _ _ (le_refl one))
      (le_congr (show Γ ⊢[PRAAx] num 4*succ m ≐ one*(num 4+num 4*m) by ipra_ring)
        (.eqRefl _) (mul_le_mul_left (num 4) hp))
  have cmp := GaussianRationalSyntheticBounds.add_monotone _ _ _ _ (bounded_real w A hcap) err
  have total := transitive (scaled_log_two_floor p m) (transitive hlower
    (rationalLE_congr (.eqRefl _) (RationalSumConstants.count_add A (num 4)) cmp))
  exact le_congr (one_mul m) (Common.mul_one_right _) (comparison_to_cleared _ _ _ _ _ _
    (fraction_represents m one (le_refl one)) (fraction_represents (A+num 4) one (le_refl one)) total)

#print axioms pole_vs_bound

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.OrdinaryPrincipalLogContradiction
