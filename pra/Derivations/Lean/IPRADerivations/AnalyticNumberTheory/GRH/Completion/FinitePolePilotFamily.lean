import IPRADerivations.AnalyticNumberTheory.GRH.Completion.FinitePolePilotPower
import IPRADerivations.AnalyticNumberTheory.GRH.Primes.Windows.PrimeRemainderLaplaceCauchyDiskCaps
import IPRADerivations.AnalyticNumberTheory.GRH.Primes.Windows.PrimeRemainderTwoRadiusSum

/-!
# A generated positive quadrature family for the finite continuation step

The finite leftward step `PrimeRemainderPositiveLaplaceFiniteStep.finite_positive_step` is stated
for abstract weight and argument programs. This module instantiates it on one explicit family
with a free cutoff and proves every hypothesis of the step for free object variables.

The family is the unit-mesh quadrature of the density `v ↦ 2^-(17v+1)` in the normalized leftward
coordinate:

* the weight at the node `i` is `2^-(17i+1)` (`weightBody`);
* the Taylor argument at the node `i` is `i` (`argumentBody`).

Its `j`-th moment over any window is `∑_{i<N} 2^-(17i+1) i^j / j!`. By
`FinitePolePilotPower.node_term` each entry is at most `1 / (2^(3j+1) 2^i)`, so the moment is at
most `8^-j` for every cutoff `N` (`moment_bound`). This is more than the Cauchy estimate of a
function bounded by one on the radius-four disk, with no inner-disk defect, and gives the table
`cauchyCaps` at every cap `B ≥ 1` and every precision (`cauchy_caps`).

`pilot_finite_positive_step` is the resulting unconditional instance of the finite step: for
free `M ≤ N`, `B ≥ 1`, `p` and `k`, with the Taylor cutoff `J = cutoff M (binaryLength (B+1))`
and `4J ≤ p`.
-/

set_option autoImplicit false
set_option maxHeartbeats 800000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.FinitePolePilotFamily

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Analysis.Products (fact)
open GaussianCoefficientNameBounds (unit unit_positive subst_unit bounded_radius_mono)
open GaussianDominantPairAlgebra (radiusPoint radius_bounded subst_radiusPoint)
open GaussianPositiveExponentialTermBound (actual_positive_fraction)
open GaussianPositiveRadiusFiniteSum (rowBounds)
open GaussianPositiveRealArithmetic (positive positiveTerms)
open GaussianRationalDistanceOrder (distance_congr distance_radius_mono_same)
open GaussianRationalExponentialTail (cutoff)
open GaussianRationalFubini (column columnBody column_entry)
open GaussianRationalHorner (canonical positive_product qmul)
open GaussianRationalMetric (bounded distanceBounded)
open GaussianRationalPolynomialExponential (factorial_positive)
open GaussianRationalReciprocal (bound_congr bounded_product)
open GaussianRootSchedule (binaryLength)
open PrimeRemainderLaplaceCauchyMomentCaps (one_moment_cap)
open PrimeRemainderLaplaceCoefficientBuffer (buffer coefficient_at)
open PrimeRemainderPositiveLaplaceCauchyPayment (cauchyAt cauchyCaps)
open PrimeRemainderPositiveLaplaceMoments (entry matrix shiftedPrefix subst_entry)
open PrimeRemainderPositiveLaplaceTail (argumentBounds positive_self_radius)
open PrimeRemainderTwoRadiusSum (decayingRows decaying_sum)
open RationalArgmin (rationalLE)

variable {n : ℕ} {Γ : List (Fm PTm n)}

/-- The weight `2^-(17i+1)` at the node `i = var 0`; the datum `var 1` is not used. -/
def weightBody : PTm 2 := radiusPoint one (unit (num 17*var 0+one))

/-- The Taylor argument `i` at the node `i = var 0`; the datum `var 1` is not used. -/
def argumentBody : PTm 2 := radiusPoint (var 0) one

theorem weight_at (i x : PTm n) : inst2 weightBody i x = radiusPoint one (unit (num 17*i+one)) := by
  simp [inst2,weightBody,subst_radiusPoint,subst_unit]

theorem argument_at (i x : PTm n) : inst2 argumentBody i x = radiusPoint i one := by
  simp [inst2,argumentBody,subst_radiusPoint]

private theorem matrix_entry (weight argument : PTm 2) (i k x : PTm n) :
    inst3 (matrix weight argument) i k x = entry weight argument i k x := by
  simp only [matrix,inst3,subst_entry,Syn.subst_var,Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_two,
    Matrix.head_cons,Matrix.tail_cons]

theorem weight_positive (i x : PTm n) : Γ ⊢[PRAAx] positive (inst2 weightBody i x) := by
  rw [weight_at]
  exact actual_positive_fraction one _ (unit_positive _)

theorem weight_canonical (i x : PTm n) : Γ ⊢[PRAAx] canonical (inst2 weightBody i x) := by
  rw [weight_at]
  exact GaussianRationalHorner.ofGaussian_canonical _ _ (unit_positive _)

theorem argument_positive (i x : PTm n) : Γ ⊢[PRAAx] positive (inst2 argumentBody i x) := by
  rw [argument_at]
  exact actual_positive_fraction i one (le_refl one)

/-- Every weight of the family is a nonnegative real. -/
theorem weights_positive (N x : PTm n) : Γ ⊢[PRAAx] positiveTerms weightBody N x :=
  .allI (.impI (weight_positive (var 0) (Syn.shift x)))

/-- Every Taylor argument of the family is a nonnegative real. -/
theorem arguments_positive (N x : PTm n) : Γ ⊢[PRAAx] positiveTerms argumentBody N x :=
  .allI (.impI (argument_positive (var 0) (Syn.shift x)))

/-- Every weight is its own positive radius. -/
theorem weight_radius (M x : PTm n) : Γ ⊢[PRAAx] rowBounds weightBody weightBody M x x :=
  .allI (.impI (positive_self_radius _ (weight_positive (var 0) (Syn.shift x))
    (weight_canonical (var 0) (Syn.shift x))))

/-- On the window of `M` nodes every Taylor argument is bounded by `M`. -/
theorem argument_bound (M x : PTm n) : Γ ⊢[PRAAx] argumentBounds argumentBody M x M := by
  unfold argumentBounds
  refine .allI (.impI ?_)
  rw [argument_at]
  let Δ := lt (var 0) (Syn.shift M) :: Γ.map Fm.shift
  have small : Δ ⊢[PRAAx] le (var 0*one) (Syn.shift M*one) := mul_le_mul_right one (le_of_lt Prf.hyp0)
  exact bounded_radius_mono _ _ _ _ _ (le_refl one) (le_refl one) small (radius_bounded (var 0) one (le_refl one))

/-- One entry of the `j`-th moment column is at most `1 / (2^(3j+1) · 2^i)`. -/
theorem entry_bound (i j x : PTm n) : Γ ⊢[PRAAx]
    bounded (inst2 (columnBody (matrix weightBody argumentBody)) i (pairT j x)) one (unit (num 3*j+one)*unit i) := by
  let W := unit (num 17*i+one)
  let a := radiusPoint i one
  let c := GaussianScalarExponentialDiagonal.coefficient a j
  have hW : Γ ⊢[PRAAx] le one W := unit_positive _
  have hF := factorial_positive (Γ := Γ) j
  have read := column_entry (Γ := Γ) (matrix weightBody argumentBody) i j x
  rw [matrix_entry] at read
  have value : entry weightBody argumentBody i j x = qmul (radiusPoint one W) c := by
    simp only [entry,weight_at,argument_at,W,c,a]
  rw [value] at read
  have hc : Γ ⊢[PRAAx] bounded c (pw i j) (fact j) :=
    GaussianRationalExponentialTail.term_bound a i j (radius_bounded i one (le_refl one))
  have prod := bounded_product (radiusPoint one W) c one W (pw i j) (fact j) hW hF (radius_bounded one W hW) hc
  have pay : Γ ⊢[PRAAx] le (one*pw i j*(unit (num 3*j+one)*unit i)) (one*(W*fact j)) :=
    le_congr (by unfold unit; ipra_ring) (by dsimp only [W,unit]; ipra_ring) (FinitePolePilotPower.node_term i j)
  exact bound_congr read.eqSymm (.eqRefl _) (.eqRefl _)
    (bounded_radius_mono _ _ _ _ _ (positive_product _ _ hW hF)
      (positive_product _ _ (unit_positive _) (unit_positive _)) pay prod)

/-- The `j`-th moment of the family over any window is at most `8^-j`. -/
theorem moment_bound (j N x : PTm n) : Γ ⊢[PRAAx]
    bounded (column (matrix weightBody argumentBody) j N x) one (unit (num 3*j)) := by
  let D := unit (num 3*j+one)
  have hD : Γ ⊢[PRAAx] le one D := unit_positive _
  have rows : Γ ⊢[PRAAx] decayingRows (columnBody (matrix weightBody argumentBody)) N (pairT j x) one D := by
    refine .allI (.impI ?_)
    simpa [D,Syn.shift,subst_pairT,subst_unit] using
      entry_bound (Γ := lt (var 0) (Syn.shift N) :: Γ.map Fm.shift) (var 0) (Syn.shift j) (Syn.shift x)
  have total := decaying_sum _ N (pairT j x) one D hD rows
  have next : Γ ⊢[PRAAx] D ≐ unit (num 3*j)*two :=
    (pw_add two (num 3*j) one).eqTrans (congrMul (.eqRefl _) (pw_one two))
  have pay : Γ ⊢[PRAAx] le (two*one*unit (num 3*j)) (one*D) :=
    le_of_eq_add (d := zero) ((congrMul (.eqRefl one) next).eqTrans (by ipra_ring))
  exact bounded_radius_mono _ _ _ _ _ hD (unit_positive _) pay total

private theorem le_mul_mono_exp (j : PTm n) {B : PTm n} (hB : Γ ⊢[PRAAx] le one B) :
    Γ ⊢[PRAAx] le (one*unit (two*j)) (B*unit (num 3*j)) :=
  le_trans (mul_le_mul_right (unit (two*j)) hB)
    (mul_le_mul_left B (pw_le_pw_exp Common.one_le_two
      (le_of_eq_add (d := j) (by ipra_ring))))

/-- The Cauchy comparison of the `j`-th moment at every cap `B ≥ 1` and every precision `p`. -/
theorem cauchy_at (j N x B p : PTm n) (hB : Γ ⊢[PRAAx] le one B) :
    Γ ⊢[PRAAx] cauchyAt weightBody argumentBody j N x B p := by
  let C := buffer weightBody argumentBody j N x
  let col := column (matrix weightBody argumentBody) j N x
  have read := coefficient_at (Γ := Γ) weightBody argumentBody j N x j (Order.lt_succ_of_le (le_refl j))
  have capped : Γ ⊢[PRAAx] bounded col B (unit (two*j)) :=
    bounded_radius_mono _ _ _ _ _ (unit_positive _) (unit_positive _)
      (le_mul_mono_exp j hB) (moment_bound j N x)
  have same : Γ ⊢[PRAAx] distanceBounded col col (unit (num 3*j)) (unit p) :=
    distance_radius_mono_same (unit_positive p) (zero_le _)
      (GaussianRationalPowerDifference.distance_refl_zero col (unit p) (unit_positive p))
  exact one_moment_cap weightBody argumentBody j N x C j B p (weights_positive N x) (arguments_positive N x)
    (.andI (bound_congr read.eqSymm (.eqRefl _) (.eqRefl _) capped)
      (distance_congr (.eqRefl _) read.eqSymm (.eqRefl _) (.eqRefl _) same))

/-- The complete table of Cauchy comparisons consumed by the finite step. -/
theorem cauchy_caps (N J x B p : PTm n) (hB : Γ ⊢[PRAAx] le one B) :
    Γ ⊢[PRAAx] cauchyCaps weightBody argumentBody N J x B p := by
  unfold cauchyCaps
  ipra_enter [hin] with [hB]
  exact cauchy_at (var 0) (Syn.shift N) (Syn.shift x) (Syn.shift B) (Syn.shift p) hB

/-- The finite leftward step on the generated family, with every hypothesis discharged. For
free cutoffs `M ≤ N`, a cap `B ≥ 1`, the Taylor cutoff `J = cutoff M (binaryLength (B+1))` and a
precision `p ≥ 4J`: the shifted quadrature over the first `M` nodes at Taylor order `J` is at
most `2(B+1)`, and every later Taylor order `J+k` changes it by at most one. -/
theorem pilot_finite_positive_step (M N x B p k : PTm n)
    (hMN : Γ ⊢[PRAAx] le M N) (hB : Γ ⊢[PRAAx] le one B) :
    let J := cutoff M (binaryLength (B+one))
    (Γ ⊢[PRAAx] le (num 4*J) p) →
    (Γ ⊢[PRAAx] rationalLE (fstT (shiftedPrefix weightBody argumentBody M J x)) (fstT (radiusPoint (two*(B+one)) one)) ⋏
      distanceBounded (shiftedPrefix weightBody argumentBody M (J+k) x)
        (shiftedPrefix weightBody argumentBody M J x) one one) := by
  intro J hp
  exact PrimeRemainderPositiveLaplaceFiniteStep.finite_positive_step weightBody argumentBody M N x B M p k hMN
    (weights_positive N x) (arguments_positive N x) (weight_radius M x) (argument_bound M x) hp
    (cauchy_caps N J x B p hB)

#print axioms pilot_finite_positive_step

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.FinitePolePilotFamily
