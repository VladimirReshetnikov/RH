import IPRADerivations.AnalyticNumberTheory.GRH.Completion.KernelExpWeights
import IPRADerivations.Analysis.Exponential.Polynomials.GaussianScalarExponentialAxis
import IPRADerivations.Analysis.RationalArithmetic.FiniteSums.WeightedSums.NodeArgumentsSlack
import IPRADerivations.Analysis.Exponential.Estimates.Lipschitz.GaussianRationalUniformExponentialLipschitz
import IPRADerivations.Analysis.RationalArithmetic.FiniteSums.GaussianRationalFiniteSumAxis
import IPRADerivations.Analysis.Exponential.Names.Identities.GaussianExponentialAddition

/-!
# The kernel comparison with the harmonic argument from the one with the named logarithm

Notation as in `KernelExpWeights`: at the base datum `x` the node `i` of the base grid `g₀` is
`N_i = b + o + i` over `b = 2^v` (`v` the grid clock), the log clock is `p`, `P = p ∸ v`, the
harmonic horizon is `H`, the mesh factor is `m = 4·2^P`, the shift is `u/v'`. The Taylor argument
of the node is the harmonic one, `a_i = (u/v') · L_i` with `L_i = logPoint(N_i, b, m, H)`; the
named logarithm of `N_i/b` has the rational samples `λ_i = GaussianPositiveRationalLogarithm.sample
P N_i b` (`logSample`), and `|L_i - λ_i| ≤ 8/2^P` when `m (N_i + b) ≤ H`
(`PrimeRemainderDyadicLaplaceLogNode.log_against_name`). Write `κ(J) = sample(q, N_i, b, J, W)`
and `E_K` for the truncated exponential.

Proved here, as object derivations for free terms:

* `relative_of_close`: `|a - w E'| ≤ w/2^(s+1)`, `w ≥ 0`, `E' - E` real and `|E' - E| ≤ 1/2^(s+1)`
  give `|a - w E| ≤ w/2^s` (two-sided, real axis; the sign of `E' - E` is split);
* `exp_axis`: the truncated exponential of a real rational is real;
* `half_close`: `|L - λ| ≤ A/B` gives `|(u/v')L/2 - (u/v')λ/2| ≤ A u/(2 B v')`;
* `shift_of_log`: `shiftComparison` with the half argument `(u/v')L/2` at the order `d+1` and the
  precision `s`, from `shiftComparison` with `(u/v')λ/2` at the precision `s+1`, `|L - λ| ≤ A/B`,
  `|(u/v')L/2| ≤ R`, `L`, `λ` real and the guard `3^(R+1) · A u · 2^(s+1) ≤ B · 2v'`: the two
  half arguments differ by at most `1/(3^(R+1) 2^(s+1))`, both lie in the disk of radius `R+1`, and
  `E_(d+1)` is `3^(R+1)`-Lipschitz there
  (`GaussianRationalUniformExponentialLipschitz.scalar_sum_lipschitz`);
* `window_shift_of_log`: `KernelExpWeights.windowShift g₀ M t (d+1) s x` from `windowLog g₀ M t d s
  x` (the comparison of the representative with the named-log argument `(u/v')λ_i/2` at the order
  `d+1` and the precision `s+1`, at every node `i < M`), `|a_i/2| ≤ R` at every node `i < M`
  (`NodeArgumentsHarmonic.halfBounded (argumentBody g₀) M x R`) and the guard `logGuard g₀ M R s x`:

    `1 ≤ v'`,   `m (N_M + b) ≤ H`,   `3^(R+1) · 8u · 2^(s+1) ≤ 2^P · 2v'`.

Not proved here: the hypothesis `windowLog` (the comparison of the representative with the
argument read on the named logarithm) and the guards. `windowLog` mentions only the representative
`κ`, the samples `λ_i` of the named logarithm of `N_i/b` and the truncation `E_(d+1)`: it is the
functional equation `κ(J) = κ(J+c) (N_i/b)^(c/W)` of the sampled exponential, with
`(N_i/b)^(c/W) = e^((u/v')λ_i/2)` at `c/W = u/(2v')` (up to the sampling error of `λ_i`) and the
truncation error of `E_(d+1)`, relative to `κ(J+c)`.
-/

set_option autoImplicit false
set_option maxHeartbeats 1600000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.KernelExpLog

open_ipra
open LeanProofs.IPRA.Analysis
open GaussianCoefficientNameBounds (unit unit_positive subst_unit bounded_radius_mono)
open GaussianDominantPairAlgebra (radiusPoint radius_bounded)
open GaussianPositiveExponentialTermBound (actual_positive_fraction)
open GaussianPositiveRealArithmetic (positive_inverse_factorial)
open GaussianRationalHorner (qmul qmul_canonical positive_product)
open GaussianRationalMetric (qsub bounded distanceBounded)
open GaussianRationalSyntheticDivision (qsub_congr)
open GaussianRationalReciprocal (bound_congr bounded_product)
open GaussianRationalDistanceOrder (distance_symmetric)
open GaussianRationalPowerAlgebra (qmul_commutative)
open GaussianReciprocalHorner (qmul_associative)
open GaussianRationalPolynomialExponential (scalarBody scalar_body_at)
open GaussianRationalFiniteSumAxis (rowAxes sum_axis)
open GaussianRationalUniformExponentialLipschitz (scalar_sum_lipschitz)
open GaussianExponentialAddition (unit_near_bound)
open RationalGaussianEmbedding (axis subst_axis axis_add axis_negative axis_multiply)
open PrimeRemainderDyadicLaplaceQuadrature (Grid nodeNum nodeDen meshScale argument argumentBody argument_body_at)
open PrimeRemainderDyadicLaplaceLogNode (logPoint log_positive log_against_name)
open SignedGammaWindowSelection.Grid (scalarAt subst_scalarAt)
open ChartRecentringCoefficients (qsub_mul_right)
open KernelNodesTerm (halfPoint)
open KernelNodesIdentity (truncatedExp)
open NodeArgumentsHarmonic (halfBounded)
open KernelExpWeights (shiftComparison stepNumerator stepShift stepDenominator windowShift)

variable {n : ℕ} {Γ : List (Fm PTm n)}

export NodeArgumentsSlack (relative_of_close)
export GaussianScalarExponentialAxis (power_axis)

/-! ### Real truncated exponentials -/

/-- The truncated exponential of a real rational is real. -/
theorem exp_axis (h K : PTm n) (hh : Γ ⊢[PRAAx] axis h) : Γ ⊢[PRAAx] axis (truncatedExp h K) := by
  refine sum_axis scalarBody K h ?_
  unfold rowAxes; ipra_enter with [hh] using [subst_axis]
  rw [scalar_body_at]
  exact axis_multiply _ _ (positive_inverse_factorial _).andE₁ (power_axis _ _ hh)

/-! ### One node -/

/-- `|L - λ| ≤ A/B` gives `|(u/v)L/2 - (u/v)λ/2| ≤ A u/(2 B v)`. -/
theorem half_close (u v L l A B : PTm n) (hv : Γ ⊢[PRAAx] le one v) (hB : Γ ⊢[PRAAx] le one B)
    (hd : Γ ⊢[PRAAx] distanceBounded L l A B) :
    Γ ⊢[PRAAx] distanceBounded (halfPoint (qmul (radiusPoint u v) L)) (halfPoint (qmul (radiusPoint u v) l))
      (A*(one*u)) (B*(two*v)) := by
  let k := qmul (radiusPoint one two) (radiusPoint u v)
  have e : ∀ z : PTm n, Γ ⊢[PRAAx] halfPoint (qmul (radiusPoint u v) z) ≐ qmul z k := fun z =>
    (qmul_associative _ _ _).eqSymm.eqTrans (qmul_commutative _ _)
  have hk : Γ ⊢[PRAAx] bounded k (one*u) (two*v) :=
    bounded_product _ _ _ _ _ _ Common.one_le_two hv (radius_bounded one two Common.one_le_two) (radius_bounded u v hv)
  have prod : Γ ⊢[PRAAx] bounded (qmul (qsub L l) k) (A*(one*u)) (B*(two*v)) :=
    bounded_product _ _ _ _ _ _ hB (positive_product _ _ Common.one_le_two hv) hd hk
  exact bound_congr ((qsub_mul_right L l k).eqSymm.eqTrans (qsub_congr (e L).eqSymm (e l).eqSymm))
    (.eqRefl _) (.eqRefl _) prod

/-- The comparison of the representative with the half argument `(u/v)L/2` from the one with
`(u/v)λ/2` at the next precision, when `|L - λ| ≤ A/B`, `|(u/v)L/2| ≤ R` and
`3^(R+1) A u 2^(s+1) ≤ 2 B v`. -/
theorem shift_of_log (q N b J c W u v L l R d s A B : PTm n)
    (hv : Γ ⊢[PRAAx] le one v) (hB : Γ ⊢[PRAAx] le one B)
    (hd : Γ ⊢[PRAAx] distanceBounded L l A B)
    (hR : Γ ⊢[PRAAx] bounded (halfPoint (qmul (radiusPoint u v) L)) R one)
    (hL : Γ ⊢[PRAAx] axis L) (hl : Γ ⊢[PRAAx] axis l)
    (guard : Γ ⊢[PRAAx] le (pw (num 3) (R+one)*(A*(one*u))*unit (succ s)) (B*(two*v)))
    (shift : Γ ⊢[PRAAx] shiftComparison q N b J c W (halfPoint (qmul (radiusPoint u v) l)) (succ d) (succ s)) :
    Γ ⊢[PRAAx] shiftComparison q N b J c W (halfPoint (qmul (radiusPoint u v) L)) (succ d) s := by
  let h := halfPoint (qmul (radiusPoint u v) L)
  let h' := halfPoint (qmul (radiusPoint u v) l)
  let D := A*(one*u)
  let Q := B*(two*v)
  let U := unit (succ s)
  let P3 := pw (num 3) (R+one)
  have hQ : Γ ⊢[PRAAx] le one Q := positive_product _ _ hB (positive_product _ _ Common.one_le_two hv)
  have hU : Γ ⊢[PRAAx] le one U := unit_positive _
  have close : Γ ⊢[PRAAx] distanceBounded h h' D Q := half_close u v L l A B hv hB hd
  have p3 : Γ ⊢[PRAAx] le one P3 := by unfold P3; ipra_pow_le
  have grow : Γ ⊢[PRAAx] le (D*U) (P3*D*U) :=
    le_congr (one_mul _) (by ipra_ring) (mul_le_mul_right (D*U) p3)
  have r1 : Γ ⊢[PRAAx] le (D*U) (one*Q) := le_congr (.eqRefl _) (one_mul _).eqSymm (le_trans grow guard)
  have d1 : Γ ⊢[PRAAx] distanceBounded h' h one U :=
    bounded_radius_mono _ _ _ _ _ hQ hU r1 (distance_symmetric h h' D Q hQ close)
  have hR' := unit_near_bound h' h R (succ s) (qmul_canonical _ _) hR d1
  have hR1 : Γ ⊢[PRAAx] bounded h (R+one) one :=
    bounded_radius_mono _ _ _ _ _ (le_refl one) (le_refl one) (mul_le_mul_right one (le_add_right R one)) hR
  have lip := scalar_sum_lipschitz h h' (R+one) D Q d hQ hR1 hR' close
  have dE : Γ ⊢[PRAAx] distanceBounded (truncatedExp h' (succ d)) (truncatedExp h (succ d)) one U :=
    bounded_radius_mono _ _ _ _ _ hQ hU (le_congr (.eqRefl _) (one_mul _).eqSymm guard)
      (distance_symmetric _ _ _ _ hQ lip)
  have ah := axis_multiply _ _ (actual_positive_fraction one two Common.one_le_two).andE₁
    (axis_multiply _ _ (actual_positive_fraction u v hv).andE₁ hL)
  have ah' := axis_multiply _ _ (actual_positive_fraction one two Common.one_le_two).andE₁
    (axis_multiply _ _ (actual_positive_fraction u v hv).andE₁ hl)
  have hax := axis_add _ _ (exp_axis h' (succ d) ah') (axis_negative _ (exp_axis h (succ d) ah))
  exact relative_of_close _ _ (truncatedExp h (succ d)) (truncatedExp h' (succ d)) s
    (PrimeRemainderPositiveLaplaceExponentialRepresentative.sample_positive (Γ := Γ) q N b (J+c) W) shift hax dE

/-! ### The window -/

/-- The sample of the named logarithm of `N_i/b` at the clock `p ∸ v` of the base grid. -/
def logSample (g₀ : Grid) (i x : PTm n) : PTm n :=
  GaussianPositiveRationalLogarithm.sample (monus (scalarAt g₀.logClock x) (scalarAt g₀.gridClock x))
    (nodeNum g₀ i x) (nodeDen g₀ x)

/-- The comparison of the representative with the named-log argument `(u/v')λ_i/2` at the order
`d+1` and the precision `s+1`, at every node `i < M` of the base grid at the datum `x`. -/
def windowLog (g₀ : Grid) (M t d s x : PTm n) : Fm PTm n := .all
  (lt (var 0) (Syn.shift M) ⟶
    shiftComparison (scalarAt g₀.kernelClock (Syn.shift x)) (nodeNum g₀ (var 0) (Syn.shift x))
      (nodeDen g₀ (Syn.shift x)) (stepNumerator g₀ (Syn.shift t) (Syn.shift x)) (stepShift g₀ (Syn.shift x))
      (stepDenominator g₀ (Syn.shift x))
      (halfPoint (qmul (radiusPoint (scalarAt g₀.shiftNumerator (Syn.shift x)) (scalarAt g₀.shiftDenominator (Syn.shift x)))
        (logSample g₀ (var 0) (Syn.shift x))))
      (succ (Syn.shift d)) (succ (Syn.shift s)))

/-- The guards of the log comparison on the window `M` for the radius `R` and the precision `s`:
`1 ≤ v'`, `m (N_M + b) ≤ H`, and `3^(R+1) · 8u · 2^(s+1) ≤ 2^(p∸v) · 2v'`. -/
def logGuard (g₀ : Grid) (M R s x : PTm n) : Fm PTm n :=
  le one (scalarAt g₀.shiftDenominator x) ⋏
  le (meshScale g₀ x*(nodeNum g₀ M x+nodeDen g₀ x)) (scalarAt g₀.source.horizon x) ⋏
  le (pw (num 3) (R+one)*(num 8*(one*scalarAt g₀.shiftNumerator x))*unit (succ s))
    (unit (monus (scalarAt g₀.logClock x) (scalarAt g₀.gridClock x))*(two*scalarAt g₀.shiftDenominator x))
ipra_subst logGuard [nodeNum,nodeDen,meshScale,subst_scalarAt,subst_unit,PrimeRemainderDyadicCutoffBound.meshFactor]

/-- One node of the window. -/
theorem node_shift_of_log (g₀ : Grid) (i M t d s R x : PTm n) (hi : Γ ⊢[PRAAx] lt i M)
    (guard : Γ ⊢[PRAAx] logGuard g₀ M R s x)
    (half : Γ ⊢[PRAAx] bounded (halfPoint (argument g₀ i x)) R one)
    (row : Γ ⊢[PRAAx] shiftComparison (scalarAt g₀.kernelClock x) (nodeNum g₀ i x) (nodeDen g₀ x)
      (stepNumerator g₀ t x) (stepShift g₀ x) (stepDenominator g₀ x)
      (halfPoint (qmul (radiusPoint (scalarAt g₀.shiftNumerator x) (scalarAt g₀.shiftDenominator x)) (logSample g₀ i x)))
      (succ d) (succ s)) :
    Γ ⊢[PRAAx] shiftComparison (scalarAt g₀.kernelClock x) (nodeNum g₀ i x) (nodeDen g₀ x)
      (stepNumerator g₀ t x) (stepShift g₀ x) (stepDenominator g₀ x) (halfPoint (argument g₀ i x)) (succ d) s := by
  let N := nodeNum g₀ i x
  let b := nodeDen g₀ x
  let H := scalarAt g₀.source.horizon x
  have hv : Γ ⊢[PRAAx] le one (scalarAt g₀.shiftDenominator x) := guard.andE₁
  have hNi : Γ ⊢[PRAAx] le N (nodeNum g₀ M x) := add_le_add_left _ (add_le_add_left _ (le_of_lt hi))
  have hH : Γ ⊢[PRAAx] le (meshScale g₀ x*(N+b)) H :=
    le_trans (mul_le_mul_left _ (add_le_add_right _ hNi)) guard.andE₂.andE₁
  have hlog := log_against_name N (scalarAt g₀.gridClock x) (scalarAt g₀.logClock x) H (le_add_right _ _) hH
  have hL : Γ ⊢[PRAAx] axis (logPoint N b (meshScale g₀ x) H) := (log_positive _ _ _ _).andE₁
  have hl : Γ ⊢[PRAAx] axis (logSample g₀ i x) := GaussianPositiveRationalLogarithm.sample_axis _ _ _
  exact shift_of_log _ _ _ _ _ _ (scalarAt g₀.shiftNumerator x) (scalarAt g₀.shiftDenominator x)
    (logPoint N b (meshScale g₀ x) H) (logSample g₀ i x) R d s (num 8) _ hv (unit_positive _) hlog half hL hl
    guard.andE₂.andE₂ row

/-- `windowShift` at the order `d+1` and the precision `s` from the comparison with the named-log
argument at the precision `s+1`, the half-argument bound and the log guards. -/
theorem window_shift_of_log (g₀ : Grid) (M t d s R x : PTm n)
    (half : Γ ⊢[PRAAx] halfBounded (argumentBody g₀) M x R)
    (guard : Γ ⊢[PRAAx] logGuard g₀ M R s x)
    (log : Γ ⊢[PRAAx] windowLog g₀ M t d s x) :
    Γ ⊢[PRAAx] windowShift g₀ M t (succ d) s x := by
  unfold windowShift
  ipra_enter [hi] with [guard] using [subst_logGuard]
  have half' := half.allOpen.wk.impE hi
  rw [argument_body_at] at half'
  have out := node_shift_of_log g₀ (var 0) (Syn.shift M) (Syn.shift t) (Syn.shift d) (Syn.shift s) (Syn.shift R)
    (Syn.shift x) hi guard half' (log.allOpen.wk.impE hi)
  simpa only [Syn.shift, ConciseIPRA.PTm.subst_succ] using out

#print axioms relative_of_close
#print axioms shift_of_log
#print axioms window_shift_of_log

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.KernelExpLog
