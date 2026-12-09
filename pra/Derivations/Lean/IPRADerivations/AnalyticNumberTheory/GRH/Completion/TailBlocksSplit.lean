import IPRADerivations.AnalyticNumberTheory.GRH.Completion.WideTransformCap

/-!
# A block of nodes of the rotated window, dominated on the real axis

Notation of `FinitePolePilotBox` and `OffAxisTest`: a finite Laplace quadrature with weights
`w_i ≥ 0` and Taylor arguments `a_i ≥ 0`, read at the datum `x`, and phases `c_i` with
`|c_i| ≤ 1`. The window over the first `N` nodes at the real displacement one, truncated at the
order `J`, is `X_N = Σ_{i<N} w_i E_J(a_i)` (`shiftedPrefix weight argument N J x`); the rotated
window is `X^c_N = Σ_{i<N} c_i w_i E_J(a_i)` (`shiftedPrefix (phasedWeight phase weight) …`).
With `c_i = e^{iτ a_i}` (sampled) the rotated window is the window seen at the off-axis point
`1 + iτ` of the chart; the only truncation in it is that of `E_J` at the REAL argument `a_i`.

The block of the nodes `N ≤ i < N+K` is itself a quadrature: weights, arguments and phases are
read at the node `N + i` through the offset program `offB` at the packed datum `(N, x)`.

Proved here, for arbitrary terms in an arbitrary context:

* `prefix_split`, `rotated_split`: `X_{N+K} = X_N + Y` and `X^c_{N+K} = X^c_N + Y^c`, where
  `Y = Σ_{i<K} w_{N+i} E_J(a_{N+i})` and `Y^c` its rotation (the block quadratures);
* `block_difference`: `X_{N+K} - X_N = Y`: the real block value is the difference of the real
  windows at displacement one;
* `block_phase_bounds`: the phase bounds of the first `N+K` nodes give those of the block;
* `rotated_dominated`: `|Y^c| ≤ Y` (positivity, exact: no truncation at an imaginary argument);
* `short_long_distance`: if `Y ≤ R/D`, then `|X^c_N - X^c_{N+K}| ≤ R/D`.

Not proved here: nothing beyond the displayed hypotheses (positivity of the weights and arguments
of the first `N+K` nodes, phases of norm at most one, the bound on the real block value).
-/

set_option autoImplicit false
set_option maxHeartbeats 1600000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TailBlocksSplit

open_ipra
open LeanProofs.IPRA.Analysis
open GaussianDominantPairAlgebra (radiusPoint)
open GaussianPositiveExponentialTermBound (positive_prefix)
open GaussianPositiveRadiusFiniteSum (boundBy sum_bound)
open GaussianPositiveRealArithmetic (positive positive_congr positive_multiply positiveTerms)
open GaussianRationalDistanceOrder (distance_symmetric)
open GaussianRationalFiniteProduct (offset_at)
open GaussianRationalFiniteSum (sum sum_canonical sum_index_congr termsEqual)
open GaussianRationalHorner (qadd qmul qmul_canonical subst_qmul)
open GaussianRationalMetric (bounded distanceBounded qsub)
open GaussianRationalPolynomialExponential (scalarBody)
open GaussianRationalReciprocal (bounded_product)
open GaussianRationalSyntheticDivision (qmul_congr qadd_congr qsub_congr qadd_sub_cancel)
open FinitePolePilotBox (phaseBounds phase_at)
open FinitePolePilotNode (explicit_radius)
open FinitePolePilotTail (offset_positive_terms)
open OffAxisTest (phasedWeight phase_entry)
open PrimeRemainderPositiveLaplaceMoments (shiftedBody shiftedPrefix shifted_entry)
open PrimeRemainderPositiveLaplaceTail (positive_self_radius)
open RationalArgmin (rationalLE)
open WideTransformCap (subst_phaseBounds)

variable {n : ℕ} {Γ : List (Fm PTm n)}

/-! ### The block as a quadrature -/

/-- The rotated weights of the block are the block of the rotated weights. -/
theorem off_phased (phase weight : PTm 2) :
    offB (phasedWeight phase weight) = phasedWeight (offB phase) (offB weight) := by
  simp only [offB,phasedWeight,subst_qmul]

/-- One node of the block: the node `N + i` of the window. -/
theorem block_entry (weight argument : PTm 2) (i J N x : PTm n) :
    Γ ⊢[PRAAx] inst2 (offB (shiftedBody weight argument)) i (pairT N (pairT J x)) ≐
      inst2 (shiftedBody (offB weight) (offB argument)) i (pairT J (pairT N x)) :=
  (offset_at (shiftedBody weight argument) N i (pairT J x)).eqTrans
    ((shifted_entry weight argument (N+i) J x).eqTrans
      ((qmul_congr (offset_at weight N i x).eqSymm
        (sum_index_congr scalarBody (.eqRefl J) (offset_at argument N i x).eqSymm)).eqTrans
        (shifted_entry (offB weight) (offB argument) i J (pairT N x)).eqSymm))

/-- **The split of the window.** `X_{N+K} = X_N + Y`, `Y` the block quadrature of the nodes
`N ≤ i < N+K`. -/
theorem prefix_split (weight argument : PTm 2) (N K J x : PTm n) :
    Γ ⊢[PRAAx] shiftedPrefix weight argument (N+K) J x ≐
      qadd (shiftedPrefix weight argument N J x) (shiftedPrefix (offB weight) (offB argument) K J (pairT N x)) := by
  unfold shiftedPrefix
  refine (GaussianRationalMatrixFiniteSums.sum_split (shiftedBody weight argument) N K (pairT J x)).eqTrans
    (qadd_congr (.eqRefl _) ?_)
  apply GaussianRationalFiniteSum.sum_congr_bounded
  unfold termsEqual
  refine .allI (.impI ?_)
  simpa only [Syn.shift,subst_pairT] using
    block_entry (Γ := lt (var 0) (Syn.shift K) :: Γ.map Fm.shift) weight argument (var 0) (Syn.shift J)
      (Syn.shift N) (Syn.shift x)

/-- **The split of the rotated window.** `X^c_{N+K} = X^c_N + Y^c`. -/
theorem rotated_split (phase weight argument : PTm 2) (N K J x : PTm n) :
    Γ ⊢[PRAAx] shiftedPrefix (phasedWeight phase weight) argument (N+K) J x ≐
      qadd (shiftedPrefix (phasedWeight phase weight) argument N J x)
        (shiftedPrefix (phasedWeight (offB phase) (offB weight)) (offB argument) K J (pairT N x)) := by
  have h := prefix_split (Γ := Γ) (phasedWeight phase weight) argument N K J x
  rw [off_phased] at h
  exact h

/-- **The real block value is a difference of real windows.** `X_{N+K} - X_N = Y`. -/
theorem block_difference (weight argument : PTm 2) (N K J x : PTm n) :
    Γ ⊢[PRAAx] qsub (shiftedPrefix weight argument (N+K) J x) (shiftedPrefix weight argument N J x) ≐
      shiftedPrefix (offB weight) (offB argument) K J (pairT N x) :=
  (qsub_congr (prefix_split weight argument N K J x) (.eqRefl _)).eqTrans
    (qadd_sub_cancel _ _ (sum_canonical (shiftedBody (offB weight) (offB argument)) K (pairT J (pairT N x))))

/-! ### Phases of the block -/

theorem phase_bound_at (phase : PTm 2) (M x i : PTm n) (h : Γ ⊢[PRAAx] phaseBounds phase M x)
    (hi : Γ ⊢[PRAAx] lt i M) : Γ ⊢[PRAAx] bounded (inst2 phase i x) one one := by
  ipra_elim h at i with [hi] using [phaseBounds]

/-- The phases of the nodes `N ≤ i < N+K` have norm at most one. -/
theorem block_phase_bounds (phase : PTm 2) (N K x : PTm n) (h : Γ ⊢[PRAAx] phaseBounds phase (N+K) x) :
    Γ ⊢[PRAAx] phaseBounds (offB phase) K (pairT N x) := by
  have shifted : Γ.map Fm.shift ⊢[PRAAx] phaseBounds phase (Syn.shift N+Syn.shift K) (Syn.shift x) := by
    simpa only [Fm.shift,subst_phaseBounds,Syn.shift,PTm.subst_add] using h.shift
  refine .allI (.impI ?_)
  let Δ := lt (var 0) (Syn.shift K) :: Γ.map Fm.shift
  have inRange : Δ ⊢[PRAAx] lt (Syn.shift N+var 0) (Syn.shift N+Syn.shift K) :=
    le_congr (add_succ _ _) (.eqRefl _) (add_le_add_left (Syn.shift N) Prf.hyp0)
  have value := GaussianRationalReciprocal.bound_congr
    (offset_at (Γ := Δ) phase (Syn.shift N) (var 0) (Syn.shift x)).eqSymm (.eqRefl _) (.eqRefl _)
    (phase_bound_at phase _ (Syn.shift x) (Syn.shift N+var 0) shifted.wk inRange)
  simpa only [Δ,Syn.shift,subst_pairT] using value

/-! ### The rotated block is dominated by the real block -/

private theorem times_unit (z c : PTm n) (hz : Γ ⊢[PRAAx] bounded z one one) (hc : Γ ⊢[PRAAx] boundBy c c) :
    Γ ⊢[PRAAx] boundBy (qmul z c) c :=
  .andI hc.andE₁ (GaussianRationalReciprocal.bound_congr (.eqRefl _) (one_mul _) (one_mul _)
    (bounded_product z c one one _ _ (le_refl one) (RationalArgmin.denominator_positive (Γ := Γ) (fstT c)) hz hc.andE₂))

/-- `|c_i w_i E_J(a_i)| ≤ w_i E_J(a_i)` for one node. -/
theorem rotated_row (phase weight argument : PTm 2) (i J x : PTm n)
    (hwi : Γ ⊢[PRAAx] positive (inst2 weight i x)) (hai : Γ ⊢[PRAAx] positive (inst2 argument i x))
    (hci : Γ ⊢[PRAAx] bounded (inst2 phase i x) one one) :
    Γ ⊢[PRAAx] boundBy (inst2 (shiftedBody (phasedWeight phase weight) argument) i (pairT J x))
      (inst2 (shiftedBody weight argument) i (pairT J x)) := by
  let term := inst2 (shiftedBody weight argument) i (pairT J x)
  have read := shifted_entry (Γ := Γ) weight argument i J x
  have base : Γ ⊢[PRAAx] boundBy (qmul (inst2 phase i x) term) term :=
    times_unit _ term hci (positive_self_radius term
      (positive_congr read.eqSymm (positive_multiply _ _ hwi (positive_prefix _ J hai)))
      (GaussianRationalHorner.canonical_congr read (qmul_canonical _ _)))
  exact GaussianPositiveRadiusFiniteSum.bound_congr
    ((phase_at phase weight argument i J x).eqSymm.eqTrans (phase_entry phase weight argument i J x))
    (.eqRefl _) base

/-- **Positivity of a quadrature dominates its rotations.** `|Σ_{i<K} c_i w_i E_J(a_i)| ≤
Σ_{i<K} w_i E_J(a_i)`, at any datum `y`. -/
theorem rotated_dominated (phase weight argument : PTm 2) (K J y : PTm n)
    (hw : Γ ⊢[PRAAx] positiveTerms weight K y) (ha : Γ ⊢[PRAAx] positiveTerms argument K y)
    (hc : Γ ⊢[PRAAx] phaseBounds phase K y) :
    Γ ⊢[PRAAx] boundBy (shiftedPrefix (phasedWeight phase weight) argument K J y)
      (shiftedPrefix weight argument K J y) := by
  unfold shiftedPrefix
  exact sum_bound _ _ K _ _ (.allI (.impI (by
    simpa only [Syn.shift,subst_pairT] using rotated_row phase weight argument (var 0) (Syn.shift J)
      (Syn.shift y) (hw.allOpen.wk.impE Prf.hyp0) (ha.allOpen.wk.impE Prf.hyp0) (hc.allOpen.wk.impE Prf.hyp0))))

/-- **The short and the long rotated windows.** If the real block value of the nodes
`N ≤ i < N+K` is at most `R/D`, the rotated windows over `N` and over `N+K` nodes are within
`R/D` of each other, at every phase program of norm at most one. -/
theorem short_long_distance (phase weight argument : PTm 2) (N K J x R D : PTm n)
    (hw : Γ ⊢[PRAAx] positiveTerms weight (N+K) x) (ha : Γ ⊢[PRAAx] positiveTerms argument (N+K) x)
    (hc : Γ ⊢[PRAAx] phaseBounds phase (N+K) x) (hD : Γ ⊢[PRAAx] le one D)
    (tail : Γ ⊢[PRAAx] rationalLE (fstT (shiftedPrefix (offB weight) (offB argument) K J (pairT N x)))
      (fstT (radiusPoint R D))) :
    Γ ⊢[PRAAx] distanceBounded (shiftedPrefix (phasedWeight phase weight) argument N J x)
      (shiftedPrefix (phasedWeight phase weight) argument (N+K) J x) R D := by
  let S := shiftedPrefix (phasedWeight phase weight) argument N J x
  let L := shiftedPrefix (phasedWeight phase weight) argument (N+K) J x
  have dom := rotated_dominated (offB phase) (offB weight) (offB argument) K J (pairT N x)
    (offset_positive_terms weight N K x hw) (offset_positive_terms argument N K x ha)
    (block_phase_bounds phase N K x hc)
  have small := explicit_radius _ _ R D dom hD tail
  have diff : Γ ⊢[PRAAx] qsub L S ≐
      shiftedPrefix (phasedWeight (offB phase) (offB weight)) (offB argument) K J (pairT N x) :=
    (qsub_congr (rotated_split phase weight argument N K J x) (.eqRefl _)).eqTrans
      (qadd_sub_cancel _ _ (sum_canonical _ _ _))
  exact distance_symmetric L S R D hD
    (GaussianRationalReciprocal.bound_congr diff.eqSymm (.eqRefl _) (.eqRefl _) small)

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TailBlocksSplit
