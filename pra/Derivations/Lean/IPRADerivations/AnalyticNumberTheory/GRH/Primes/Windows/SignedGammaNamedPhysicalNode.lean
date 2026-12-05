import IPRADerivations.AnalyticNumberTheory.GRH.Primes.Windows.SignedGammaNamedGeometricCenter
import IPRADerivations.Analysis.Names.Differences.GaussianNamedDifferenceAlgebra
import IPRADerivations.Analysis.Names.Order.GaussianNamedRealOrderLinear
import IPRADerivations.Analysis.RationalArithmetic.Complex.GaussianRationalInverseQuadraticAlgebra

/-!
# Move the exact geometric center to an independently spaced node

The rational center ratio is exact. Multiplying it by the named
increment exponential gives the named exponential at the sum of the
physical center and the increment, with the same original logarithm.
-/

set_option autoImplicit false
set_option maxHeartbeats 780000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.SignedGammaNamedPhysicalNode

open_ipra
open LeanProofs.IPRA.Analysis
open GaussianDominantPairAlgebra (radiusPoint)
open GaussianEuclideanDistanceName (pointCN)
open GaussianExponentialConstantPowers (constant_cross_congr)
open GaussianGammaAdjacentCutoff (multiply_cross)
open GaussianGammaCanonicalExponent (constantF constant_regular)
open GaussianGammaFiniteApproximantName (exponentialInputData exponential_input)
open GaussianNameArithmetic (addData addF add_equivalent add_fast multiplyData multiplyF multiply_fast)
open GaussianNameBounds (U U_positive)
open GaussianNameEquivalence (crossEquivalent cross_refl cross_symm cross_to_diagonal cross_trans)
open GaussianNameRingLaws
  (add_zero_left multiply_commutative multiply_zero_right negativeData negativeF negative_equivalent negative_fast
   right_distributive zeroF zero_fast)
open GaussianPositiveRationalLogarithm (logF)
open GaussianRationalHorner (qadd qzero)
open GaussianRationalMetric (qnegative qnegative_canonical qsub)
open GaussianRationalSyntheticDivision (qadd_congr qzero_add)
open SignedGammaNamedGeometricCenter (centerExpData centerExpF center_exponential centerLogData centerLogF slopeData)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def exponentF : PR 2 := multiplyF constantF logF
def exponentData (S M t : PTm n) : PTm n :=
  multiplyData constantF logF (qsub qzero t) (slopeData S M)

def sampleF : PR 2 := GaussianRadiusExponentialName.nameF exponentF
def sampleData (S M t : PTm n) : PTm n := exponentialInputData exponentF (exponentData S M t)

private theorem slope_regular (S M : PTm n) (hS : Γ ⊢[PRAAx] le one S) :
    Γ ⊢[PRAAx] pointCN logF (slopeData S M) :=
  GaussianPositiveRationalLogarithm.name_regular _ _
    (.andI (pw_one_le (Common.one_le_succ S) M) (pw_one_le hS M))

private theorem exponent_regular (S M t : PTm n) (hS : Γ ⊢[PRAAx] le one S) :
    Γ ⊢[PRAAx] pointCN exponentF (exponentData S M t) :=
  multiply_fast _ _ _ _ (constant_regular _) (slope_regular S M hS)

private theorem negative_scale (f : PR 2) (x c : PTm n) (hf : Γ ⊢[PRAAx] pointCN f x) :
    Γ ⊢[PRAAx] crossEquivalent (negativeF (multiplyF constantF f)) (multiplyF constantF f)
      (negativeData (multiplyData constantF f c x)) (multiplyData constantF f (qsub qzero c) x) := by
  let Z := negativeData c
  let C := constantF
  let N := negativeF C
  let D := GaussianNamedDifference.nameF zeroF C
  let dx := GaussianNamedDifference.data Z c
  let a := qsub qzero c
  let P := multiplyF f zeroF
  let p := multiplyData f zeroF x Z
  let V := multiplyF f C
  let v := multiplyData f C x c
  let W := multiplyF C f
  let w := multiplyData C f c x
  have hC := constant_regular (Γ := Γ) c
  have hZ := zero_fast (Γ := Γ) Z
  have hn := negative_fast C c hC
  have hd := GaussianNamedDifference.name_regular zeroF C Z c hZ hC
  have hp := multiply_fast f zeroF x Z hf hZ
  have hv := multiply_fast f C x c hf hC
  have hw := multiply_fast C f c x hC hf
  have dc : Γ ⊢[PRAAx] crossEquivalent D C dx a :=
    cross_trans _ _ _ _ _ _ (add_zero_left N (negativeData c) hn)
      (GaussianNamedRealOrderLinear.negative_constant c)
  have target := multiply_cross f f D C x x dx a hf hf hd (constant_regular a) (cross_refl _ _ hf) dc
  have target' := cross_trans _ _ _ _ _ _ target (multiply_commutative f C x a hf (constant_regular a))
  have distributed := GaussianNamedDifferenceAlgebra.distribute f zeroF C x Z c hf hZ hC
  have vz := multiply_zero_right (Γ := Γ) f x Z (negativeData w)
  have vw : Γ ⊢[PRAAx] crossEquivalent V W v w := multiply_commutative f C x c hf hC
  have nv := negative_equivalent V W v w hv hw (cross_to_diagonal _ _ _ _ vw)
  have dropProducts := add_equivalent P zeroF (negativeF V) (negativeF W) p (negativeData w) (negativeData v) (negativeData w)
    hp (zero_fast (negativeData w)) (negative_fast V v hv) (negative_fast W w hw) (cross_to_diagonal _ _ _ _ vz) (cross_to_diagonal _ _ _ _ nv)
  have source := cross_trans _ _ _ _ _ _ distributed
    (cross_trans _ _ _ _ _ _ dropProducts (add_zero_left (negativeF W) (negativeData w) (negative_fast W w hw)))
  exact cross_trans _ _ _ _ _ _ (cross_symm _ _ _ _ source) target'

private theorem negative_sum (t h : PTm n) :
    Γ ⊢[PRAAx] qadd (qsub qzero t) (qsub qzero h) ≐ qsub qzero (qadd t h) :=
  (qadd_congr (.eqRefl (qsub qzero t)) (qzero_add (qnegative h) (qnegative_canonical h))).eqTrans
    (GaussianRationalInverseQuadraticAlgebra.subtract_sum qzero t h)

private theorem exponent_add (S M t h : PTm n) (hS : Γ ⊢[PRAAx] le one S) :
    let x := exponentData S M t
    let y := exponentData S M h
    Γ ⊢[PRAAx] crossEquivalent (addF exponentF exponentF) exponentF (addData x y)
      (exponentData S M (qadd t h)) := by
  intro x y
  let C := constantF
  let a := qsub qzero t
  let b := qsub qzero h
  let z := slopeData S M
  let Q := addF C C
  let d := addData a b
  have hz := slope_regular S M hS
  have ha := constant_regular (Γ := Γ) a
  have hb := constant_regular (Γ := Γ) b
  have distributive := right_distributive C C logF a b z ha hb hz
  have sum : Γ ⊢[PRAAx] crossEquivalent Q C d (qsub qzero (qadd t h)) :=
    cross_trans _ _ _ _ _ _ (GaussianGammaEulerShift.constant_sum_cross a b)
      (constant_cross_congr _ _ (negative_sum t h))
  have combine := multiply_cross Q C logF logF d (qsub qzero (qadd t h)) z z
    (add_fast _ _ _ _ ha hb) (constant_regular _) hz hz sum (cross_refl _ _ hz)
  exact cross_trans _ _ _ _ _ _ (cross_symm _ _ _ _ distributive) combine

private theorem exponential_add (S M t h : PTm n) (hS : Γ ⊢[PRAAx] le one S) :
    let x := sampleData S M t
    let y := sampleData S M h
    Γ ⊢[PRAAx] crossEquivalent (multiplyF sampleF sampleF) sampleF
      (multiplyData sampleF sampleF x y) (sampleData S M (qadd t h)) := by
  intro x y
  let f := exponentF
  let a := exponentData S M t
  let b := exponentData S M h
  let c := exponentData S M (qadd t h)
  let R := U f a+U f b
  let ax := GaussianRadiusExponentialName.data R a
  let by' := GaussianRadiusExponentialName.data R b
  let g := addF f f
  let d := addData a b
  have ha := exponent_regular S M t hS
  have hb := exponent_regular S M h hS
  have hc := exponent_regular S M (qadd t h) hS
  have iA := exponential_input f a ha
  have iB := exponential_input f b hb
  have iC := exponential_input f c hc
  have wa := GaussianExponentialRadiusIndependence.input_widen f _ R a iA (le_add_right _ _)
  have wb := GaussianExponentialRadiusIndependence.input_widen f _ R b iB (le_add_left _ _)
  have ca := GaussianExponentialRadiusIndependence.same_input_cross f _ R a iA wa
  have cb := GaussianExponentialRadiusIndependence.same_input_cross f _ R b iB wb
  have rx := GaussianRadiusExponentialName.name_regular f _ a iA
  have ry := GaussianRadiusExponentialName.name_regular f _ b iB
  have rax := GaussianRadiusExponentialName.name_regular f R a wa
  have rby := GaussianRadiusExponentialName.name_regular f R b wb
  have pair := multiply_cross sampleF sampleF sampleF sampleF x ax y by' rx rax ry rby ca cb
  have rpos : Γ ⊢[PRAAx] le one R := le_trans (U_positive f a) (le_add_right (U f a) (U f b))
  have add := GaussianExponentialAddition.exponential_add_cross f f R a b rpos wa wb
  have id := GaussianExponentialReference.add_input f f R a b wa wb
  have cc := GaussianExponentialRadiusIndependence.independent_radii_proper g f (R+R) _ d c id iC
    (exponent_add S M t h hS)
  exact cross_trans _ _ _ _ _ _ pair (cross_trans _ _ _ _ _ _ add cc)

/-- The exact cube-centered base and the fine-node factor use the same
named exponential at the sum of their two physical arguments. -/
theorem center_times_increment (S M h : PTm n)
    (hS : Γ ⊢[PRAAx] le one S) (hM : Γ ⊢[PRAAx] le one M) :
    let t := radiusPoint one M
    let e := radiusPoint S (succ S)
    let x := sampleData S M h
    Γ ⊢[PRAAx] crossEquivalent (multiplyF constantF sampleF) sampleF
      (multiplyData constantF sampleF e x) (sampleData S M (qadd t h)) := by
  intro t e x
  let f := exponentF
  let d := exponentData S M t
  let g := negativeF centerLogF
  let c := negativeData (centerLogData S M)
  have hz := slope_regular S M hS
  have hg := negative_fast centerLogF (centerLogData S M)
    (multiply_fast constantF logF t (slopeData S M) (constant_regular t) hz)
  have hf := exponent_regular S M t hS
  have hi := exponent_regular S M h hS
  have iG := exponential_input g c hg
  have iF := exponential_input f d hf
  have iI := exponential_input f (exponentData S M h) hi
  have comp := GaussianExponentialRadiusIndependence.independent_radii_proper g f _ _ c d iG iF
    (negative_scale logF (slopeData S M) t hz)
  have center : Γ ⊢[PRAAx] crossEquivalent constantF sampleF e (sampleData S M t) :=
    cross_trans _ _ _ _ _ _ (cross_symm _ _ _ _ (center_exponential S M hS hM)) comp
  have hx := GaussianRadiusExponentialName.name_regular f _ _ iI
  have ht := GaussianRadiusExponentialName.name_regular f _ _ iF
  have product := multiply_cross constantF sampleF sampleF sampleF e (sampleData S M t) x x
    (constant_regular e) ht hx hx center (cross_refl _ _ hx)
  exact cross_trans _ _ _ _ _ _ product (exponential_add S M t h hS)

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.SignedGammaNamedPhysicalNode
