import IPRADerivations.AnalyticNumberTheory.GRH.Completion.LargeValueChain
import IPRADerivations.Analysis.RationalArithmetic.Directions.GaussianRationalTravelScaling
import IPRADerivations.Analysis.RationalArithmetic.Norms.GaussianBounds.GaussianRationalInvertibleNorm
import IPRADerivations.Analysis.RationalArithmetic.Powers.GaussianPowers.GaussianRationalPowerDifference
import IPRADerivations.Analysis.RationalArithmetic.Complex.GaussianFieldTactics

/-!
# A straight segment is a chain for the large-value search

Notation of `LargeValueChain`: a chain is a program `point` with `z_k = point(k, x)`, and
`chainData point p a b N x` says that for every `k < N` both `z_k` and `z_{k+1}` lie in the disk
`|z| ≤ p/(p+1)` and `|z_{k+1} - z_k| ≤ a/b`.

Here the chain is the straight segment

    z_k = z_0 + k·h                                     (`segPoint z_0 h k`, `segment z0 h`)

with Gaussian rationals `z_0 = z0(x)`, `h = h(x)` given by programs of the datum `x`. Proved:

* `segment_combination`: for `N = j + k`, `N·z_k = j·z_0 + k·z_N` (convexity, exact identity);
* `segment_disk`: if `|z_0| ≤ r/s`, `|z_N| ≤ r/s` and `r/s ≤ p/(p+1)` (i.e. `r(p+1) ≤ p s`),
  then `|z_k| ≤ p/(p+1)` for every `k ≤ N` (`N ≥ 1`): `|z_k| ≤ (j r/s + k r/s)/N = r/s`;
* `segment_step`: `z_{k+1} - z_k = h`, so `|h| ≤ a/b` gives the step bound;
* `segment_chain`: hence `chainData (segment z0 h) p a b N x`.

Not proved here: nothing beyond the displayed hypotheses (the two endpoints in the disk
`|z| ≤ r/s`, `r(p+1) ≤ p s`, `|h| ≤ a/b`, `s, b ≥ 1`). An axis-parallel two-segment path is not
treated: a broken line would need a piecewise program and is left to a later module if needed.
-/

set_option autoImplicit false
set_option maxHeartbeats 1000000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.ValuePathSegment

open_ipra
open LeanProofs.IPRA.Analysis
open GaussianCoefficientNameBounds (bounded_radius_mono)
open GaussianDominantPairAlgebra (radiusPoint radius_bounded subst_radiusPoint)
open GaussianRationalHorner (qadd qmul canonical qadd_canonical positive_product subst_qadd subst_qmul)
open GaussianRationalMetric (bounded distanceBounded qsub)
open GaussianRationalReciprocal (bound_congr bounded_product)
open LargeValueChain (chainData)

variable {n : ℕ} {Γ : List (Fm PTm n)}

/-- The point `z_0 + k·h` of the segment. -/
def segPoint (z0 h k : PTm n) : PTm n := qadd z0 (qmul (radiusPoint k one) h)
ipra_subst segPoint [subst_qadd, subst_qmul, subst_radiusPoint]

/-- The segment as a chain program: `point(k, x) = z0(x) + k·h(x)`. -/
def segment (z0 h : PTm 1) : PTm 2 := segPoint (inst1 z0 (var 1)) (inst1 h (var 1)) (var 0)

theorem segment_at (z0 h : PTm 1) (k x : PTm n) :
    inst2 (segment z0 h) k x = segPoint (inst1 z0 x) (inst1 h x) k := by
  simp only [segment, inst2, subst_segPoint, subst_inst1, Syn.subst_var, Matrix.cons_val_zero,
    Matrix.cons_val_one]

/-! ## Two exact identities -/

/-- **Convexity.** For `N = j + k`: `N·z_k = j·z_0 + k·z_N`. -/
theorem segment_combination (z0 h j k N : PTm n) (hN : Γ ⊢[PRAAx] N ≐ j+k) :
    Γ ⊢[PRAAx] qmul (radiusPoint N one) (segPoint z0 h k) ≐
      qadd (qmul (radiusPoint j one) (segPoint z0 h zero))
        (qmul (radiusPoint k one) (segPoint z0 h N)) := by
  ipra_gauss_eq with [hN] using [segPoint, radiusPoint, GaussianDominantPairAlgebra.radiusNumerator]

/-- **The increment.** `z_{k+1} - z_k = 1·h`. -/
theorem segment_increment (z0 h k : PTm n) :
    Γ ⊢[PRAAx] qmul (radiusPoint one one) h ≐ qsub (segPoint z0 h (succ k)) (segPoint z0 h k) := by
  ipra_gauss_eq using [segPoint, radiusPoint, GaussianDominantPairAlgebra.radiusNumerator]

/-! ## The disk and the step -/

/-- **Every point of the segment lies in the disk.** If both endpoints satisfy `|z| ≤ r/s` and
`r(p+1) ≤ p s`, then `|z_k| ≤ p/(p+1)` for `k ≤ N`, `N ≥ 1`. -/
theorem segment_disk (z0 h r s p N k : PTm n) (hs : Γ ⊢[PRAAx] le one s)
    (hN : Γ ⊢[PRAAx] le one N) (hk : Γ ⊢[PRAAx] le k N) (hρ : Γ ⊢[PRAAx] le (r*succ p) (p*s))
    (start : Γ ⊢[PRAAx] bounded (segPoint z0 h zero) r s)
    (finish : Γ ⊢[PRAAx] bounded (segPoint z0 h N) r s) :
    Γ ⊢[PRAAx] bounded (segPoint z0 h k) p (succ p) := by
  have hs1 : Γ ⊢[PRAAx] le one (one*s) := le_congr (.eqRefl _) (one_mul s).eqSymm hs
  have eN : Γ ⊢[PRAAx] N ≐ monus N k+k := (eq_add_of_le hk).eqTrans (add_comm _ _)
  have bj := bounded_product (radiusPoint (monus N k) one) (segPoint z0 h zero) (monus N k) one r s
    (le_refl one) hs (radius_bounded (monus N k) one (le_refl one)) start
  have bk := bounded_product (radiusPoint k one) (segPoint z0 h N) k one r s
    (le_refl one) hs (radius_bounded k one (le_refl one)) finish
  have sum := GaussianRationalPowerDifference.bounded_sum_same _ _ _ _ _ hs1 bj bk
  have scaled : Γ ⊢[PRAAx] bounded (qmul (radiusPoint N one) (segPoint z0 h k))
      (monus N k*r+k*r) (one*s) :=
    bound_congr (segment_combination z0 h (monus N k) k N eN).eqSymm (.eqRefl _) (.eqRefl _) sum
  have back := bounded_product (radiusPoint one N) _ one N _ _ hN hs1 (radius_bounded one N hN) scaled
  have inv : Γ ⊢[PRAAx] qmul (radiusPoint one N) (radiusPoint N one) ≐
      GaussianRationalReciprocal.qone :=
    GaussianRationalTravelScaling.inverse_radius N one hN (le_refl one)
  have round := GaussianRationalInvertibleNorm.qmul_roundtrip (radiusPoint one N) (radiusPoint N one)
    (segPoint z0 h k) inv (qadd_canonical _ _)
  have atk := bound_congr round (.eqRefl _) (.eqRefl _) back
  refine bounded_radius_mono _ _ _ _ _ (positive_product _ _ hN hs1) (Common.one_le_succ p) ?_ atk
  have m := mul_le_mul_left N hρ
  exact le_congr
    ((congrMul eN (.eqRefl _)).eqTrans
      (by ipra_ring : Γ ⊢[PRAAx] (monus N k+k)*(r*succ p) ≐ one*(monus N k*r+k*r)*succ p))
    (by ipra_ring) m

/-- **The step.** `|h| ≤ a/b` gives `|z_{k+1} - z_k| ≤ a/b`. -/
theorem segment_step (z0 h a b k : PTm n) (hb : Γ ⊢[PRAAx] le one b)
    (hh : Γ ⊢[PRAAx] bounded h a b) :
    Γ ⊢[PRAAx] distanceBounded (segPoint z0 h (succ k)) (segPoint z0 h k) a b :=
  bound_congr (segment_increment z0 h k) (one_mul a) (one_mul b)
    (bounded_product (radiusPoint one one) h one one a b (le_refl one) hb
      (radius_bounded one one (le_refl one)) hh)

/-! ## The chain -/

/-- **A straight segment is a chain.** If the endpoints `z_0`, `z_N` of the segment
`z_k = z0(x) + k·h(x)` satisfy `|z| ≤ r/s`, `r(p+1) ≤ p s` and `|h| ≤ a/b`, then
`chainData (segment z0 h) p a b N x`. -/
theorem segment_chain (z0 h : PTm 1) (p a b r s N x : PTm n)
    (hs : Γ ⊢[PRAAx] le one s) (hb : Γ ⊢[PRAAx] le one b) (hρ : Γ ⊢[PRAAx] le (r*succ p) (p*s))
    (start : Γ ⊢[PRAAx] bounded (segPoint (inst1 z0 x) (inst1 h x) zero) r s)
    (finish : Γ ⊢[PRAAx] bounded (segPoint (inst1 z0 x) (inst1 h x) N) r s)
    (step : Γ ⊢[PRAAx] bounded (inst1 h x) a b) :
    Γ ⊢[PRAAx] chainData (segment z0 h) p a b N x := by
  unfold chainData
  ipra_enter [hk] with [hs, hb, hρ, start, finish, step]
    using [GaussianRationalMetric.subst_bounded, subst_segPoint, subst_inst1]
  simp only [segment_at]
  have hk' : _ ⊢[PRAAx] le (succ (var 0)) (Syn.shift N) := hk
  have hN : _ ⊢[PRAAx] le one (Syn.shift N) := le_trans (Common.one_le_succ _) hk'
  exact .andI (segment_disk _ _ _ _ _ _ _ hs hN (le_of_lt hk) hρ start finish)
    (.andI (segment_disk _ _ _ _ _ _ _ hs hN hk' hρ start finish) (segment_step _ _ _ _ _ hb step))

#print axioms segment_disk
#print axioms segment_chain

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.ValuePathSegment
