import IPRADerivations.Analysis.LinearAlgebra.Matrices.GaussianRotatedAverage
import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalExponentialKernelTest

/-! # A column test using the original rotated sums

The comparison values, cover and aggregate period are all given
before passing to polynomial coefficients. The two weight budgets
refer to the fixed weights and to their change, respectively. -/

set_option autoImplicit false
set_option maxHeartbeats 3400000
set_option maxRecDepth 27700

namespace LeanProofs.IPRA.Analysis.GaussianMatrixRotation

open_ipra

open GaussianMinorProjection (fits)
open GaussianRationalConjugation (point)
open GaussianRationalDistanceOrder (distance_congr distance_radius_mono_same)
open GaussianRationalFiniteSum (sum)
open GaussianRationalHorner (qmul)
open GaussianRationalMetric (distanceBounded qnormSq squaredTolerance)
open GaussianRationalOrbitMoments (reference stable tag weightBounds sample initialOrder
  gridHeight fine massPrecision)
open GaussianRationalReciprocal (bound_congr)
open GaussianRationalRelativeNormAlgebra (kernelTest midpoint)
open GaussianRationalSyntheticDivision (qone)
open RationalArgmin (rationalLE)
open RationalColumnPeak (pairedPeak pairedValue directCover cover_of_direct comparisons_of_cover
  periodEstimate aggregate_period_bound)
open RationalInnerInverse (kernel)
open RationalMatrixAlgebra (smallEntries)

variable {n : ℕ} {Γ : List (Fm PTm n)}
  {J p k j Y h x H L T S B F : PTm n}

/-- Fixed and varying weights with their bounds and the two comparison selectors. -/
structure Rule where
  fixed : PTm 2
  cap : PTm 2
  varying : PTm 2
  change : PTm 2
  index : PTm 2
  witness : PTm 2

def columnData (d : Data) (w : Rule) (J p k j Y h x H L T S B F N M t R G Z U A E : PTm n) :=
  let y := pairedValue Y (pairedPeak Y h j) j
  let z := turns d N M x G (L*T)
  let s := setup d N M x G (L*T) t
  fits d.ambient d.size (inst1 d.count x) x ⋏
    le one R ⋏ weightBounds w.fixed w.cap M x R ⋏ le (ap2 (sumF w.cap) M x) (G*R) ⋏
    (sum (qmul (point (rightProfile d)) w.fixed) M x ≐ qone) ⋏
    distanceBounded y (reference (leftProfile d) N x) F (L*T) ⋏
    directCover (rawSample d) (stable w.fixed) w.varying w.change tag w.index w.witness
      z M s L S Y h j B T ⋏
    periodEstimate J p k j Z U (averageTotal d w.varying N M x G (L*T) t) A E (L*T) ⋏
    le (A+two*(k*(E*H))) (z*(two*(two*S))*B)

ipra_subst columnData

theorem column_test (d : Data) (w : Rule) (N M t R G Z U A E : PTm n)
    (ht : Γ ⊢[PRAAx] le one T) (hl : Γ ⊢[PRAAx] le one L)
    (hj : Γ ⊢[PRAAx] lt j k) (hk : Γ ⊢[PRAAx] smallEntries (kernel J p k) k k H one)
    (room : Γ ⊢[PRAAx] le (succ F) (two*(two*S)*B))
    (high : Γ ⊢[PRAAx] rationalLE (squaredTolerance B T) (qnormSq (pairedValue Y (pairedPeak Y h j) j)))
    (row : Γ ⊢[PRAAx] columnData d w J p k j Y h x H L T S B F N M t R G Z U A E) :
    let y := pairedValue Y (pairedPeak Y h j) j
    let z := turns d N M x G (L*T)
    let s := setup d N M x G (L*T) t
    Γ ⊢[PRAAx] kernelTest (sample (familyCode d)) (stable w.fixed) w.varying
      (midpoint (stable w.fixed) w.varying) w.change tag z M s L y y S B T := by
  intro y z s
  dsimp only [columnData] at row
  ipra_rcases row as ⟨valid,hr,cap,mass,hn,near,cover,period,fit⟩
  let f := familyCode d
  let m := degreeSum d x
  let r := width d x
  let q := massPrecision G (L*T)
  have hq := Common.one_le_mul _ _ hl ht
  have c := rotated_cover d x (initialOrder f m r N M x q+t) N (gridHeight f m r N M x q)
    (fine f m r N M x q) valid ht cover
  have e := average_tracking d N t valid hr hq cap mass hn near
  have a := average_identity d (stable w.fixed) N M x G (L*T) t valid
  have b := average_identity d w.varying N M x G (L*T) t valid
  exact .andI (comparisons_of_cover ht high (cover_of_direct hl c))
    (.andI (distance_radius_mono_same hq
      (le_congr (.eqRefl _) (mul_assoc _ _ _).eqSymm (mul_le_mul_left z room))
      (distance_congr (.eqRefl _) a.eqSymm (.eqRefl _) (.eqRefl _) e))
      (bound_congr b.eqSymm (.eqRefl _) (.eqRefl _) (aggregate_period_bound hq hj hk fit period)))

#print axioms column_test

end LeanProofs.IPRA.Analysis.GaussianMatrixRotation
