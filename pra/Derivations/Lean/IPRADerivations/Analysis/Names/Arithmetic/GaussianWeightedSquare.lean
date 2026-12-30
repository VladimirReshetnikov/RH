import IPRADerivations.Analysis.Names.Order.GaussianFastValueCut
import IPRADerivations.Analysis.RationalArithmetic.Complex.GaussianRationalConjugation
import IPRADerivations.Analysis.RationalArithmetic.Powers.GaussianPowers.GaussianRationalProductApproximation

/-! # Fast names for weighted squared moduli

On the closed unit disk the map `z ↦ conj(z) * z * w` has Lipschitz
constant `2*A` for `|w| ≤ A`. A single input clock therefore works for
every point and weight satisfying these bounds, even when `A = 0`. -/

set_option autoImplicit false
set_option maxHeartbeats 1400000
set_option maxRecDepth 27700

namespace LeanProofs.IPRA.Analysis.GaussianWeightedSquare

open_ipra

open GaussianCoefficientNameBounds (unit unit_positive)
open GaussianEuclideanDistanceName (pointCN point_cn_at)
open GaussianFastValueCut (exponent query_budget regularity_budget)
open GaussianRationalConjugation (point point_bound point_distance)
open GaussianRationalDistanceOrder (distance_congr distance_triangle_same distance_radius_mono)
open GaussianRationalHorner (qmul positive_product)
open GaussianRationalMetric (bounded distanceBounded)
open GaussianRationalReciprocal (bound_congr bounded_product_one bounded_product_one_left)
open GaussianRationalRoundedPower (distance_mul_left_one distance_mul_right_one)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def clock (p A : PTm n) : PTm n := exponent (two*A) p
def data (A w x : PTm n) : PTm n := pairT A (pairT w x)
def value (f : PR 2) (p A w x : PTm n) : PTm n :=
  let z := ap2 f (clock p A) x
  qmul (qmul (point z) z) w
def nameF (f : PR 2) : PR 2 := PTm.toPR
  (value f (var 0) (fstT (var 1)) (fstT (sndT (var 1))) (sndT (sndT (var 1))) : PTm 2)

ipra_subst clock [two,GaussianFastValueCut.subst_exponent]
ipra_subst data
ipra_subst value [GaussianRationalHorner.subst_qmul,GaussianRationalConjugation.subst_point]

theorem clock_budget (p A : PTm n) : Γ ⊢[PRAAx] le ((two*A)*unit p) (unit (clock p A)) :=
  query_budget _ _

theorem sample_at (f : PR 2) (p A w x : PTm n) :
    Γ ⊢[PRAAx] ap2 (nameF f) p (data A w x) ≐
      qmul (qmul (point (ap2 f (clock p A) x)) (ap2 f (clock p A) x)) w := by
  change Γ ⊢[PRAAx] ap2 (nameF f) p (data A w x) ≐ value f p A w x
  simpa [nameF,data,pairVector,pairVectorField] using
    (toPR_pairVector_eq (Γ := Γ) (k := 2) (value f (var 0) (var 1) (var 2) (var 3)) p ![A,w,x])

/-- The observation retains any rational bound on the weight. -/
theorem sample_bound (f : PR 2) (p A w x C D : PTm n)
    (hz : Γ ⊢[PRAAx] bounded (ap2 f (clock p A) x) one one)
    (hD : Γ ⊢[PRAAx] le one D) (hw : Γ ⊢[PRAAx] bounded w C D) :
    Γ ⊢[PRAAx] bounded (ap2 (nameF f) p (data A w x)) C D :=
  bound_congr (sample_at f p A w x).eqSymm (by ipra_ring) (.eqRefl _)
    (bounded_product_one_left hD
      (bounded_product_one (point_bound _ _ _ (le_refl one) hz) hz) hw)

theorem variation {z y w A C D : PTm n}
    (hz : Γ ⊢[PRAAx] bounded z one one) (hy : Γ ⊢[PRAAx] bounded y one one)
    (hw : Γ ⊢[PRAAx] bounded w A one) (hD : Γ ⊢[PRAAx] le one D)
    (h : Γ ⊢[PRAAx] distanceBounded z y C D) :
    Γ ⊢[PRAAx] distanceBounded (qmul (qmul (point z) z) w)
      (qmul (qmul (point y) y) w) ((two*A)*C) D := by
  have first := distance_mul_right_one hD hz (point_distance _ _ _ _ hD h)
  have second := distance_mul_left_one hD (point_bound _ _ _ (le_refl one) hy) h
  exact distance_congr (.eqRefl _) (.eqRefl _) (by ipra_ring) (.eqRefl _)
    (distance_mul_right_one hD hw (distance_triangle_same _ _ _ _ _ _ hD first second))

theorem regular_at (f : PR 2) (A w x p q : PTm n)
    (hf : Γ ⊢[PRAAx] pointCN f x)
    (hp : Γ ⊢[PRAAx] bounded (ap2 f (clock p A) x) one one)
    (hq : Γ ⊢[PRAAx] bounded (ap2 f (clock q A) x) one one)
    (hw : Γ ⊢[PRAAx] bounded w A one) :
    Γ ⊢[PRAAx] distanceBounded (ap2 (nameF f) p (data A w x)) (ap2 (nameF f) q (data A w x))
      (unit p+unit q) (unit p*unit q) := by
  have hd := positive_product (Γ := Γ) _ _ (unit_positive (clock p A)) (unit_positive (clock q A))
  have raw := variation hp hq hw hd (point_cn_at f x (clock p A) (clock q A) hf)
  exact distance_congr (sample_at f p A w x).eqSymm (sample_at f q A w x).eqSymm (.eqRefl _) (.eqRefl _)
    (distance_radius_mono _ _ _ _ _ _ hd (positive_product _ _ (unit_positive p) (unit_positive q))
      (regularity_budget (two*A) p q) raw)

def unitInputs (f : PR 2) (x : PTm n) : Fm PTm n :=
  .all (bounded (ap2 f (var 0) (Syn.shift x)) one one)

ipra_subst unitInputs [Syn.subst_shift,Syn.shift_subst]

private theorem unit_at (f : PR 2) (x k : PTm n)
    (hu : Γ ⊢[PRAAx] unitInputs f x) :
    Γ ⊢[PRAAx] bounded (ap2 f k x) one one := by
  simpa using hu.allE k

theorem regular (f : PR 2) (A w x : PTm n)
    (hf : Γ ⊢[PRAAx] pointCN f x)
    (hu : Γ ⊢[PRAAx] unitInputs f x)
    (hw : Γ ⊢[PRAAx] bounded w A one) : Γ ⊢[PRAAx] pointCN (nameF f) (data A w x) := by
  ipra_enter with [hf,hu,hw]
  exact regular_at f _ _ _ (var 1) (var 0) hf (unit_at _ _ _ hu) (unit_at _ _ _ hu) hw

#print axioms clock_budget
#print axioms sample_at
#print axioms sample_bound
#print axioms variation
#print axioms regular_at
#print axioms regular

end LeanProofs.IPRA.Analysis.GaussianWeightedSquare
