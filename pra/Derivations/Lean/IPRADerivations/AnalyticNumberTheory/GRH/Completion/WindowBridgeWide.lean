import IPRADerivations.AnalyticNumberTheory.GRH.Completion.WindowBridgeSum
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.WideRightConcrete

/-!
# The Mellin-weighted window quadrature on the wide grid against the Dirichlet names

Notation of `WideRightConcrete`: for programs `S q d a b H j m` of one variable, the grid
`g = wideGrid S q d a b j H m` (dyadic clock `v = decayClock q a b j H m`, `b_v = 2^v`, offset `0`, the
twisted source with cutoff `E^b`, `E = decayCutoff q b b m`), the Mellin precision
`p = widePoint S q d a b j H m`, the Mellin point `z = mellinPoint a b j (bH) b` with `B = b²`
(`z/B = −s`, `s = a/b + i(j − bH)/b`), `I = 1/(s(s−1))`, the panel count `N = panels g (E^b) x`
(nodes `1 ≤ y_i ≤ E^b`), the Dirichlet names `characterNames`, `principalName`, `twistedNames` at
the name clock. Notation of `WindowBridgeSum`: `M = mellinBody g p z B`, the node multiplier
`point(p, z/B + 1, y_i) ≈ y_i^{-s}`, and the window, barrier, logarithm and centre bodies of `g`.

## Result

* `window_against_names_wide`: under the hypotheses of `WideRightConcrete.mellin_against_twisted_wide`
  and the near rows of `g` on its `N` panels,

      dist((count q + 1)·(Σ_i M_i·Bar_i/(b_v D) + Σ_i M_i·logShare_i − Σ_i M_i·windowShare_i
             − Σ_i M_i·c₋/(b_v F)),
           I·(characterNames + principalName − twistedNames)) ≤ 2^{-m},

  i.e. the Mellin-weighted window quadrature `Σ_i y_i^{-s}·(1/b_v)(Bar_i/D − R(y_i))` equals the
  explicit barrier, logarithm and centre quadratures minus the twisted Dirichlet names times
  `1/(s(s−1))` (divided by `count q + 1`), within `2^{-m}`.
* `wide_clock_ready`: the dyadic clock of the wide grid is at most its Mellin precision (so the
  source of the wide grid is ready).

Not proved here (explicit hypotheses of `window_against_names_wide`): the point and twist conditions
`hq hd ho hc hb ha hσ` of `mellin_against_twisted_wide`, and the near rows `hn` of the wide grid on
its panels: for every node `i < N`, at the node's integer cutoff `k_i`, `k_i ≤ E^b` and the near
bound of order `1` with both centres `0`, `k_i·R_k² ≤ D_k²·k_i`, i.e. the positive part of the
uncentred integer remainder `H(k) − (H_{k·M} − H_M)/φ(q)` of the twisted source is at most `1`.
That near bound is an analytic input that is not available for this grid (the existing near bounds
are for the configured sources of `NearRowsCofinal`, with their own centres and orders). The grid is
the wide Mellin grid (near order `0`, barrier clock `0`, centres `0`, no kernel), not the grid of the
continuation's window, and the barrier, logarithm and centre quadratures are left as finite sums.
-/

set_option autoImplicit false
set_option maxHeartbeats 2400000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.WindowBridgeWide

open_ipra
open LeanProofs.IPRA.Analysis
open GaussianCoefficientNameBounds (unit)
open GaussianRationalHorner (qadd qmul)
open GaussianRationalMetric (distanceBounded qsub)
open GaussianRationalSyntheticDivision (qadd_congr qmul_congr qsub_congr qadd_sub_cancel)
open GaussianRationalDistanceOrder (distance_congr)
open GaussianRootSchedule (binaryLength)
open GeneratedExponentTables (count)
open DecayGridConcrete (scalarAt_var decayClock)
open DecayScheduleFeasible (decayCutoff)
open MellinBridgePower (mellinPoint atomFactor)
open MellinTwistPrincipal (principalName)
open PrimeRemainderDyadicLaplaceQuadrature (sourceReady nearRows)
open PrimeRemainderMellinDirichletPrefix (panels)
open PrimeRemainderMellinPrimeTranspose (nodeBody)
open StageOneOverlapClassSum (headPrecision nameClock)
open WideRightConcrete (wideGrid widePoint widePrecision wideMesh mellin_against_twisted_wide)
open WideRightNames (characterNames twistedNames)
open WindowBridgeSum (times windowBody centreBody barrierBody mellinBody window_mellin_bridge)

variable {Γ : List (Fm PTm 1)}

/-- **The dyadic clock of the wide grid is at most its Mellin precision.** -/
theorem wide_clock_ready (S q d a b H j m : PTm 1) :
    Γ ⊢[PRAAx] le (decayClock q a b j H m) (widePoint S q d a b j H m) := by
  let v := decayClock q a b j H m
  let E := decayCutoff q b b m
  have decay : Γ ⊢[PRAAx] le v (DecayScheduleSmall.decayPrecisionLevel q d b E b (succ m)
      (binaryLength (b*b*(b*b))+succ m) v) :=
    le_trans (le_add_right v v) (le_trans (le_add_left _ _) (le_add_left _ _))
  have wide : Γ ⊢[PRAAx] le v (widePrecision S q d a b j H m) :=
    le_trans decay (WideRightSchedule.level_decay S q d b E b (succ m) (binaryLength (b*b*(b*b))+succ m) v)
  exact le_trans wide (MellinCostSchedule.head_precision_later _ b)

/-- **The source of the wide grid is ready** for `1 ≤ q`. -/
theorem wide_source_ready (S q d a b H j m : PTm 1) (hq : Γ ⊢[PRAAx] le one q) :
    Γ ⊢[PRAAx] sourceReady (wideGrid S q d a b j H m) (var 0) := by
  simp only [sourceReady, scalarAt_var]
  exact .andI (wide_clock_ready S q d a b H j m) (.andI hq (.andI (le_refl one) (.eqRefl _)))

/-- **The Mellin-weighted window quadrature on the wide grid against the twisted Dirichlet names.** -/
theorem window_against_names_wide (S q d a b H j m : PTm 1)
    (hq : Γ ⊢[PRAAx] le one q) (hd : Γ ⊢[PRAAx] Primes.prime d)
    (ho : Γ ⊢[PRAAx] par d ≐ one) (hc : Γ ⊢[PRAAx] gcd q d ≐ one)
    (hb : Γ ⊢[PRAAx] le one b)
    (ha : Γ ⊢[PRAAx] lt b a) (hσ : Γ ⊢[PRAAx] le a (S*b))
    (hn : Γ ⊢[PRAAx] nearRows (wideGrid S q d a b j H m)
      (panels (wideGrid S q d a b j H m) (pw (decayCutoff q b b m) b) (var 0)) (var 0)) :
    let g := wideGrid S q d a b j H m
    let E := decayCutoff q b b m
    let N := panels g (pw E b) (var 0)
    let r₀ := binaryLength (b*b*(b*b))+succ m
    let r := widePrecision S q d a b j H m
    let s := nameClock r b
    let I := atomFactor (mellinPoint a b j (b*H) b) (b*b)
    let M := mellinBody g (widePoint S q d a b j H m) (mellinPoint a b j (b*H) b) (b*b)
    Γ ⊢[PRAAx] distanceBounded
      (qmul (StandardGaussianFiniteFolds.naturalPoint (succ (count q)))
        (qsub
          (qadd (GaussianRationalFiniteSum.sum (times M (barrierBody g)) N (var 0))
            (GaussianRationalFiniteSum.sum (times M (WindowBridgeSum.logBody g)) N (var 0)))
          (qadd (GaussianRationalFiniteSum.sum (times M (windowBody g)) N (var 0))
            (GaussianRationalFiniteSum.sum (times M (centreBody g)) N (var 0)))))
      (qmul I (qsub (qadd (characterNames q d s a b j (b*H)) (principalName q a b j H r₀))
        (twistedNames q d s a b j (b*H))))
      one (unit m) := by
  intro g E N r₀ r s I M
  let SW := GaussianRationalFiniteSum.sum (times M (windowBody g)) N (var 0)
  let SP := GaussianRationalFiniteSum.sum (nodeBody g (widePoint S q d a b j H m) (mellinPoint a b j (b*H) b) (b*b))
    N (var 0)
  let SC := GaussianRationalFiniteSum.sum (times M (centreBody g)) N (var 0)
  let SB := GaussianRationalFiniteSum.sum (times M (barrierBody g)) N (var 0)
  let SL := GaussianRationalFiniteSum.sum (times M (WindowBridgeSum.logBody g)) N (var 0)
  have bridge : Γ ⊢[PRAAx] qadd (qadd SW SP) SC ≐ qadd SB SL :=
    window_mellin_bridge g (widePoint S q d a b j H m) (mellinPoint a b j (b*H) b) (b*b) N (var 0)
      (wide_source_ready S q d a b H j m hq) hn
  have shuffle : Γ ⊢[PRAAx] qadd (qadd SW SC) SP ≐ qadd (qadd SW SP) SC :=
    (GaussianRationalSumAlgebra.qadd_associative SW SC SP).eqTrans
      ((qadd_congr (.eqRefl SW) (GaussianReciprocalHorner.qadd_commutative SC SP)).eqTrans
        (GaussianRationalSumAlgebra.qadd_associative SW SP SC).eqSymm)
  have prime : Γ ⊢[PRAAx] qsub (qadd SB SL) (qadd SW SC) ≐ SP :=
    (qsub_congr (shuffle.eqTrans bridge).eqSymm (.eqRefl _)).eqTrans
      (qadd_sub_cancel (qadd SW SC) SP (GaussianRationalFiniteSum.sum_canonical _ _ _))
  have mellin := mellin_against_twisted_wide (Γ := Γ) S q d a b H j m hq hd ho hc hb ha hσ
  exact distance_congr (qmul_congr (.eqRefl _) prime.eqSymm) (.eqRefl _) (.eqRefl _) (.eqRefl _) mellin

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.WindowBridgeWide
