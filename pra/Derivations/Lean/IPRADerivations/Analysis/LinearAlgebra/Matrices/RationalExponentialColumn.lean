import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalExponentialKernelTest

/-! # Column maxima with independent rotation grids

The number of inner nodes, normalizing scalar, sampling precision
and rotation count can all vary with the selected column. Control
is needed only when the column has a sample above tolerance. -/

set_option autoImplicit false
set_option maxHeartbeats 3950000
set_option maxRecDepth 27700

namespace LeanProofs.IPRA.Analysis.RationalColumnPeak

open_ipra

open GaussianExponentialPolynomialSum (family)
open GaussianRationalConjugation (point)
open GaussianRationalFiniteSum (sum subst_sum)
open GaussianRationalHorner (qmul)
open GaussianRationalMetric (distanceBounded squaredTolerance qnormSq
  subst_squaredTolerance subst_qnormSq subst_distanceBounded)
open GaussianRationalOrbitMoments (reference sample stable tag target gridSize input
  subst_reference subst_target subst_gridSize subst_input)
open GaussianRationalReciprocal (normNumerator subst_normNumerator)
open GaussianRationalRelativeNormAlgebra (kernelSum subst_kernelSum normalizedWeights midpoint)
open RationalArgmin (rationalLE subst_rationalLE)
open RationalInnerInverse (kernel)
open RationalMatrixAlgebra (smallEntries)

variable {n : ℕ} {Γ : List (Fm PTm n)}
  {a b C D count u W g I V : PTm 2}
  {J p k j Y h x H L T S B m r N t Z R A E F : PTm n}

def exponentialAt (a b C D count u W g I V : PTm 2)
    (J p k j Y h x H L T S B m r N t Z R A E F : PTm n) :=
  let i := pairedPeak Y h j
  let y := pairedValue Y i j
  let M := inst2 count zero x
  let w := normalizedWeights count (point b) u
  let q := target w M x (L*T)
  let f := family a b C D
  let nrot := gridSize f m r N M x q
  let s := input f m r N M x q t
  let P := sample f
  lt i h ⟶ rationalLE (squaredTolerance B T) (qnormSq y) ⟶
    le one (normNumerator (sum (qmul (point b) u) M x)) ⋏
    distanceBounded y (reference a N x) F (L*T) ⋏
    directCover P (stable w) W g tag I V nrot M s L S Y h j B T ⋏
    periodEstimate J p k j Z R (kernelSum P W tag nrot M s) A E (L*T) ⋏
    le (A+two*(k*(E*H))) (nrot*(two*(two*S))*B)

ipra_subst exponentialAt [subst_pairedPeak,subst_pairedValue,subst_inst2,subst_target,
  subst_gridSize,subst_input,subst_rationalLE,subst_squaredTolerance,subst_qnormSq,
  subst_normNumerator,subst_sum,subst_distanceBounded,subst_reference,subst_directCover,
  subst_periodEstimate,subst_kernelSum,PTm.subst_mul,PTm.subst_add,InductTactics.subst_two]

theorem paired_of_exponential (ht : Γ ⊢[PRAAx] le one T) (hl : Γ ⊢[PRAAx] le one L)
    (hj : Γ ⊢[PRAAx] lt j k) (hk : Γ ⊢[PRAAx] smallEntries (kernel J p k) k k H one)
    (room : Γ ⊢[PRAAx] le (succ F) (two*(two*S)*B))
    (budget : Γ ⊢[PRAAx] le (two*(two*(two*(two*(two*S))))) L)
    (row : Γ ⊢[PRAAx] exponentialAt a b C D count u W g I V
      J p k j Y h x H L T S B m r N t Z R A E F) :
    Γ ⊢[PRAAx] pairedAt Y Y h j B T := by
  let M := inst2 count zero x
  let w := normalizedWeights count (point b) u
  let q := target w M x (L*T)
  let f := family a b C D
  let nrot := gridSize f m r N M x q
  let s := input f m r N M x q t
  have hn : Γ ⊢[PRAAx] le one nrot := GaussianBalancedRadiusSyntax.unit_positive _
  unfold pairedAt
  ipra_enter [hi] with [hn,ht,hl,hj,hk,room,budget,row]
  refine control_of_kernels (P := sample f) (A := stable w) (D := W)
    (C := midpoint (stable w) W) (g := g) (t := tag) (M := M) (x := s) hn ht hl budget ?_
  ipra_enter [high] with [hi,ht,hl,hj,hk,room,row]
  ipra_rcases (row.impE hi).impE high as ⟨nz,near,cover,period,fit⟩
  exact exponential_kernel_test a b C D count u W g I V m r N t Z R A E F
    ht hl hj hk room high nz near cover period fit

#print axioms paired_of_exponential

end LeanProofs.IPRA.Analysis.RationalColumnPeak
