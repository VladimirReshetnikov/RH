import IPRADerivations.AnalyticNumberTheory.GRH.Completion.WideCapTruncation
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.ActualScheduleAssembly

/-!
# The quadrature overlap of consecutive stages from the recentring and the truncation

Notation as in `WideCapTruncation`: at the stage datum `y` the short window `M` has the Taylor
polynomial `F_M` of degree `d`, at the next stage datum `y'` the polynomial `F'_M` of degree `d'`;
`v` is the chart coordinate about the next centre, `z = (4+v)/8`; `r_i` are the recentred
coefficients of `F_M` at `z = 1/2` in the chart coordinate and `T_(d'+1)(v) = ∑_{d' < i ≤ d} r_i v^i`
is the part that the next chart does not carry.

The overlap `chartOverlap F'_M F_M (k+2)` consumed by the iteration (`quadratureOverlap` of
`ActualScheduleAssembly`) splits into

1. the truncation: `|T_(d'+1)(v)| ≤ 2^-(k+3)` on `|v| ≤ 1` (`WideCapTruncation.truncation_bound`,
   proved, under the guard `truncationGuard`);
2. the recentring: `|F'_M(v/8) + T_(d'+1)(v) - F_M((4+v)/8)| ≤ 2^-(k+3)` on `|v| ≤ 1`
   (`chartRecentring`, a named hypothesis).

`stage_overlap` derives the overlap from the germ cap on `|z| ≤ 32`, the coefficient table of the
long window `N ≥ M` at the current stage, the order relations of `truncation_bound`, the guard and
the recentring. `schedule_orders` proves the order relations on the concrete schedule of
`ActualScheduleClock` (with `I` the half degree `m`, `p = 10m`, `d+1 = 2m`), and `concrete_overlap`
gives `ActualScheduleAssembly.quadratureOverlap` for the concrete programs from the density inputs,
the germ inputs with the wide cap, the observation of the stage `t` at its demand, the guard and the
recentring.

Design. The design is (b) of the work package: the germ cap is taken on the disk `|z| ≤ 32`
(`WideCapCoefficients`), not on the pilot's disk `|z| ≤ 4`. Design (a) does not suffice: with the
pilot's cap the summands of the tail decay only like `B · 28^-i`, and the pilot's guards tie the
next degree to its demand by `5(d'+1) ≤ k` (the payment guard at the stage `t+1`), so the tail is
about `B · 2^(-0.96 k)` whatever the slack program; the decay `2^(-7(d'+1))` on the wide disk beats
`2^-(k+3)` with a margin of about `0.4 k`.

Not proved here:

* `chartRecentring` (the recentring). It contains two statements: the exact binomial expansion
  `F_M((4+v)/8) = ∑_{i ≤ d} r_i v^i`, which is finite algebra of the coefficient table
  (`GaussianScalarExponentialDiagonal.diagonal_at_sum` per node and the interchange of the node and
  degree sums); and the kernel recentring `|F'_M(v/8) - ∑_{i ≤ d'} r_i v^i| ≤ 2^-(k+3)`: the
  coefficient `c_i(M)` at the datum `y'` against `8^i r_i`, i.e. the kernel sample of the next stage
  (exponent lower by half the shift) against the kernel sample of the current stage times the
  exponential of half the Taylor argument, summed against the moments of order above `d`. This
  comparison needs the kernel estimate between the named logarithm and the harmonic `logPoint`
  (`PrimeRemainderDyadicLaplaceLogNode.log_against_name`, error `8/2^(logClock - gridClock)`) and
  is the analytic content left open;
* `truncationGuard`: `(d+1)^2 (B+1) 2^(k+3) ≤ 2^(7(d'+1))`, where `B` is the cap of the stage `t`
  and `d'` the degree of the stage `t+1`. On the concrete schedule `d'+1 = ⌊k/5⌋`, so this asks
  about `k ≥ 22 + 2.5 log₂(B+1) + 5 log₂(d+1)` (from `7⌊k/5⌋ ≥ 1.4k - 5.6`); it holds when the
  demand is large against the cap and the logarithm of the degree. The schedule does not enforce
  it: at an intermediate stage it compares the cap of the stage `t` with the demand computed from
  the cap of the stage `t+1`, and at the final stage the demand is free;
* in `concrete_overlap`: the density inputs, the germ inputs with the wide cap, and the observation
  of the stage `t` (the coefficient table that the iteration carries; the overlap therefore holds
  inside the iteration step, not as a stage input fixed in advance).
-/

set_option autoImplicit false
set_option maxHeartbeats 1600000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.WideCapOverlap

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.SequenceComposition (length subst_length)
open GaussianCoefficientNameBounds (unit unit_positive subst_unit bounded_radius_mono)
open GaussianDominantPairAlgebra (radiusPoint subst_radiusPoint)
open GaussianPositiveRealArithmetic (positiveTerms subst_positiveTerms)
open GaussianRationalDistanceOrder (distance_symmetric distance_triangle_same)
open GaussianRationalFiniteSum (sum_canonical)
open GaussianRationalHorner (canonical evaluate qadd qmul subst_qadd subst_qmul subst_evaluate)
open GaussianRationalMetric (bounded distanceBounded subst_bounded subst_distanceBounded)
open GaussianRationalReciprocal (bound_congr)
open ActualScheduleAssembly (densityInputs quadratureOverlap)
open ActualScheduleClock (capProgram cap_at tail halfDegree demand demand_at degreeProgram degree_at degree_succ)
open ActualScheduleWindow (windowProgram window_guard)
open ActualLaplaceStep (stepClock)
open FinitePolePilotChain (diskCap subst_diskCap)
open FinitePolePilotIteration (stageObservation)
open FinitePolePilotTransfer (coefficientRows chartOverlap)
open PrimeRemainderDyadicLaplaceQuadrature (Grid argumentBody nearRows positive_grid sourceReady weightBody)
open PrimeRemainderLaplaceCauchyDiskCaps (canonicalCoefficients)
open PrimeRemainderLaplaceCoefficientBuffer (buffer subst_buffer)
open GaussianRootSchedule (binaryLength)
open WideCapCoefficients (columnCaps subst_columnCaps low_caps high_caps disk_circle)
open WideCapTruncation (tailValue subst_tailValue tail_bound)

variable {n : ℕ} {Γ : List (Fm PTm n)}

/-! ### The two named statements -/

/-- The recentring (named hypothesis): for every `v` with `|v| ≤ 1`,
`|F'_M(v/8) + T_(d'+1)(v) - F_M((4+v)/8)| ≤ 2^-(k+3)`, where `F'_M` is the Taylor polynomial of
degree `d'` of the window `M` at the datum `y'` and `F_M` that of degree `d` at the datum `y`. -/
def chartRecentring (weight argument : PTm 2) (M d d' y y' k : PTm n) : Fm PTm n := .all
  (bounded (var 0) one one ⟶
    distanceBounded
      (qadd (evaluate (buffer weight argument (Syn.shift d') (Syn.shift M) (Syn.shift y'))
          (qmul (radiusPoint one (num 8)) (var 0)))
        (tailValue weight argument (Syn.shift M) (Syn.shift d) (succ (Syn.shift d')) (Syn.shift y) (var 0)))
      (evaluate (buffer weight argument (Syn.shift d) (Syn.shift M) (Syn.shift y))
        (qmul (radiusPoint one (num 8)) (qadd (radiusPoint (num 8) two) (var 0))))
      one (unit (succ (Syn.shift k+two))))
ipra_subst chartRecentring [Syn.shift_subst,Syn.subst_shift]

theorem recentring_at (weight argument : PTm 2) (M d d' y y' k v : PTm n)
    (h : Γ ⊢[PRAAx] chartRecentring weight argument M d d' y y' k) (hv : Γ ⊢[PRAAx] bounded v one one) :
    Γ ⊢[PRAAx] distanceBounded
      (qadd (evaluate (buffer weight argument d' M y') (qmul (radiusPoint one (num 8)) v))
        (tailValue weight argument M d (succ d') y v))
      (evaluate (buffer weight argument d M y) (qmul (radiusPoint one (num 8)) (qadd (radiusPoint (num 8) two) v)))
      one (unit (succ (k+two))) := by
  ipra_elim h at v with [hv] using [chartRecentring]

/-- The truncation guard: `(d+1)^2 (B+1) 2^(k+3) ≤ 2^(7(d'+1))`. -/
def truncationGuard (d d' B k : PTm n) : Fm PTm n :=
  le (succ d*(succ d*(B+one))*unit (succ (k+two))) (unit (num 7*succ d'))
ipra_subst truncationGuard

/-! ### The overlap -/

private theorem overlap_point (X T Y k : PTm n) (hTc : Γ ⊢[PRAAx] canonical T)
    (hT : Γ ⊢[PRAAx] bounded T one (unit (succ (k+two))))
    (hr : Γ ⊢[PRAAx] distanceBounded (qadd X T) Y one (unit (succ (k+two)))) :
    Γ ⊢[PRAAx] distanceBounded X Y one (unit (k+two)) := by
  have hpos := unit_positive (Γ := Γ) (succ (k+two))
  have eq : Γ ⊢[PRAAx] GaussianRationalMetric.qsub (qadd X T) X ≐ T :=
    (GaussianRationalSyntheticDivision.qsub_congr (GaussianReciprocalHorner.qadd_commutative X T) (.eqRefl X)).eqTrans
      (GaussianReciprocalHorner.qsub_add_cancel T X hTc)
  have d1 : Γ ⊢[PRAAx] distanceBounded (qadd X T) X one (unit (succ (k+two))) :=
    bound_congr eq.eqSymm (.eqRefl _) (.eqRefl _) hT
  have tri := distance_triangle_same _ _ _ one one (unit (succ (k+two))) hpos
    (distance_symmetric _ _ _ _ hpos d1) hr
  have e : Γ ⊢[PRAAx] unit (succ (k+two)) ≐ unit (k+two)*two := pw_succ two (k+two)
  exact bounded_radius_mono _ _ _ _ _ hpos (unit_positive _)
    (le_congr (by ipra_ring) ((one_mul _).eqTrans e).eqSymm (le_refl (unit (k+two)*two))) tri

private theorem overlap_from_caps (weight argument : PTm 2) (M d d' I y y' B k v : PTm n)
    (low : Γ ⊢[PRAAx] columnCaps weight argument M (succ I) y (B+one) (num 5))
    (high : Γ ⊢[PRAAx] columnCaps weight argument M (succ d) y (B+one) one)
    (h5 : Γ ⊢[PRAAx] le (num 5*succ d') (succ I))
    (guard : Γ ⊢[PRAAx] truncationGuard d d' B k)
    (rec : Γ ⊢[PRAAx] chartRecentring weight argument M d d' y y' k)
    (hv : Γ ⊢[PRAAx] bounded v one one) :
    Γ ⊢[PRAAx] distanceBounded (evaluate (buffer weight argument d' M y') (qmul (radiusPoint one (num 8)) v))
      (evaluate (buffer weight argument d M y) (qmul (radiusPoint one (num 8)) (qadd (radiusPoint (num 8) two) v)))
      one (unit (k+two)) := by
  have tb := tail_bound weight argument M d I y B (succ d') v low high h5 hv
  have small : Γ ⊢[PRAAx] bounded (tailValue weight argument M d (succ d') y v) one (unit (succ (k+two))) :=
    bounded_radius_mono _ _ _ _ _ (unit_positive _) (unit_positive _)
      (le_congr (.eqRefl _) (one_mul _).eqSymm guard) tb
  exact overlap_point _ _ _ k (sum_canonical _ _ _) small (recentring_at weight argument M d d' y y' k v rec hv)

/-- The overlap of the quadrature charts of consecutive stages, from the wide germ cap and the
coefficient table of the long window at the current stage (truncation), the guard, and the
recentring. -/
theorem stage_overlap (weight argument : PTm 2) (M N d d' I y y' C B p k : PTm n)
    (hMN : Γ ⊢[PRAAx] le M N)
    (hw : Γ ⊢[PRAAx] positiveTerms weight N y) (ha : Γ ⊢[PRAAx] positiveTerms argument N y)
    (hC : Γ ⊢[PRAAx] length C ≐ succ d) (hcan : Γ ⊢[PRAAx] canonicalCoefficients C d (succ d))
    (wide : Γ ⊢[PRAAx] diskCap C (num 32) one B one)
    (obs : Γ ⊢[PRAAx] coefficientRows weight argument N d y C p)
    (hI : Γ ⊢[PRAAx] le I d) (h8 : Γ ⊢[PRAAx] le (num 8*I) p) (h4 : Γ ⊢[PRAAx] le (num 4*d) p)
    (h5 : Γ ⊢[PRAAx] le (num 5*succ d') (succ I))
    (guard : Γ ⊢[PRAAx] truncationGuard d d' B k)
    (rec : Γ ⊢[PRAAx] chartRecentring weight argument M d d' y y' k) :
    Γ ⊢[PRAAx] chartOverlap (buffer weight argument d' M y') (buffer weight argument d M y) (k+two) := by
  have circle := disk_circle C (num 32) B wide
  have low := low_caps weight argument M N d I y C B p hMN hw ha hC hcan circle obs hI h8
  have high := high_caps weight argument M N d y C B p hMN hw ha hC hcan circle obs h4
  unfold chartOverlap
  ipra_enter [hv] with [low,high,h5,guard,rec] using [subst_columnCaps,subst_truncationGuard,
    subst_chartRecentring,subst_buffer,subst_radiusPoint,subst_unit,PTm.subst_num]
  exact overlap_from_caps weight argument _ _ _ _ _ _ _ _ (var 0) low high h5 guard rec hv

/-! ### The order relations on the concrete schedule -/

private theorem five_succ : Γ ⊢[PRAAx] (num 5 : PTm n) ≐ succ (num 4) := .eqRefl _

private theorem succ_pred_le (q : PTm n) : Γ ⊢[PRAAx] le (succ (pred q)) (succ q) := by
  refine .orE (zero_or_succ q) ?_ ?_
  · have h : ((q ≐ zero) :: Γ) ⊢[PRAAx] q ≐ zero := Prf.hyp0
    exact le_congr (congrSucc ((congrPred h).eqTrans pred_zero)).eqSymm (congrSucc h).eqSymm
      (le_refl (succ zero))
  · exact le_congr Prf.hyp0 (.eqRefl _) (le_succ_self q)

/-- On the concrete schedule, with `m` the half degree, `p = D(t,k,x)`, `d = Dg(t,p,x)` and
`d' = Dg(t+1,k,x)`: `m ≤ d`, `8m ≤ p`, `4d ≤ p` and `5(d'+1) ≤ m+1`. -/
theorem schedule_orders (cap : PTm 2) (extra : PTm 3) (t k x : PTm n) :
    let m := halfDegree cap extra t k x
    let p := ap3 (demand cap extra) t k x
    let d := inst3 degreeProgram t p x
    let d' := inst3 degreeProgram (succ t) k x
    Γ ⊢[PRAAx] le m d ⋏ le (num 8*m) p ⋏ le (num 4*d) p ⋏ le (num 5*succ d') (succ m) := by
  intro m p d d'
  let B := inst2 cap t x
  let S := stepClock B (k+two)+binaryLength (two*(two*(B+one)))
  let e := inst3 extra t k x
  have hm : Γ ⊢[PRAAx] m ≐ num 4*(S+one)+k+e := .eqRefl _
  have hd : Γ ⊢[PRAAx] succ d ≐ two*m := degree_succ cap extra t k x
  have hp : Γ ⊢[PRAAx] p ≐ num 10*m := demand_at cap extra t k x
  have md : Γ ⊢[PRAAx] le m d := by
    have h1 : Γ ⊢[PRAAx] two*m ≐ two*(num 4*(S+one)+k+e) := congrMul (.eqRefl two) hm
    have h2 : Γ ⊢[PRAAx] succ m+(num 4*S+num 3+k+e) ≐ succ (num 4*(S+one)+k+e)+(num 4*S+num 3+k+e) :=
      congrAdd (congrSucc hm) (.eqRefl _)
    have below : Γ ⊢[PRAAx] le (succ m) (two*m) :=
      le_of_eq_add (d := num 4*S+num 3+k+e) (h1.eqTrans ((by ipra_ring : Γ ⊢[PRAAx]
        two*(num 4*(S+one)+k+e) ≐ succ (num 4*(S+one)+k+e)+(num 4*S+num 3+k+e)).eqTrans h2.eqSymm))
    exact Common.le_of_lt_succ (le_congr (.eqRefl _) hd.eqSymm below)
  have m8 : Γ ⊢[PRAAx] le (num 8*m) p := le_of_eq_add (d := two*m) (hp.eqTrans (by ipra_ring))
  have d4 : Γ ⊢[PRAAx] le (num 4*d) p := by
    have a : Γ ⊢[PRAAx] le (num 4*d) (num 4*succ d) := mul_le_mul_left (num 4) (le_succ_self d)
    have b : Γ ⊢[PRAAx] le (num 4*succ d) p :=
      le_of_eq_add (d := two*m) (hp.eqTrans ((by ipra_ring : Γ ⊢[PRAAx] num 10*m ≐ num 4*(two*m)+two*m).eqTrans
        (congrAdd (congrMul (.eqRefl _) hd.eqSymm) (.eqRefl _))))
    exact le_trans a b
  have h5 : Γ ⊢[PRAAx] le (num 5*succ d') (succ m) := by
    show Γ ⊢[PRAAx] le (num 5*succ (inst3 degreeProgram (succ t) k x)) (succ m)
    rw [degree_at]
    let q := quo k (num 5)
    have a : Γ ⊢[PRAAx] le (num 5*succ (pred q)) (num 5*succ q) := mul_le_mul_left (num 5) (succ_pred_le q)
    have b : Γ ⊢[PRAAx] le (num 5*q) k := Division.mul_quo_le five_succ
    have c : Γ ⊢[PRAAx] le (num 5*succ q) (k+num 5) :=
      le_congr (by ipra_ring) (.eqRefl _) (Common.add_le_add b (le_refl (num 5)))
    have f : Γ ⊢[PRAAx] le (k+num 5) (succ m) :=
      le_of_eq_add (d := num 4*S+e) ((congrSucc hm).eqTrans (by ipra_ring))
    exact le_trans a (le_trans c f)
  exact .andI md (.andI m8 (.andI d4 h5))

/-! ### The overlap on the concrete schedule -/

/-- `ActualScheduleAssembly.quadratureOverlap` on the concrete schedule at a stage `t < T` and the
demand `k` of the stage `t+1`, from the density inputs and the germ inputs (with the wide cap) of
the stage `t`, the observation of the stage `t` at its demand, the truncation guard and the
recentring. -/
theorem concrete_overlap (g : Grid) (cap : PTm 2) (extra G : PTm 3) (t k x : PTm n)
    (density : Γ ⊢[PRAAx] densityInputs g (windowProgram g cap) (demand cap extra) t k x)
    (hC : Γ ⊢[PRAAx] length (inst3 G t (ap3 (demand cap extra) t k x) x) ≐
      succ (inst3 degreeProgram t (ap3 (demand cap extra) t k x) x))
    (hcan : Γ ⊢[PRAAx] canonicalCoefficients (inst3 G t (ap3 (demand cap extra) t k x) x)
      (inst3 degreeProgram t (ap3 (demand cap extra) t k x) x)
      (succ (inst3 degreeProgram t (ap3 (demand cap extra) t k x) x)))
    (wide : Γ ⊢[PRAAx] diskCap (inst3 G t (ap3 (demand cap extra) t k x) x) (num 32) one (inst2 cap t x) one)
    (obs : Γ ⊢[PRAAx] stageObservation (weightBody g) (argumentBody g) (windowProgram g cap) degreeProgram G t
      (ap3 (demand cap extra) t k x) x)
    (guard : Γ ⊢[PRAAx] truncationGuard (inst3 degreeProgram t (ap3 (demand cap extra) t k x) x)
      (inst3 degreeProgram (succ t) k x) (inst2 cap t x) k)
    (rec : Γ ⊢[PRAAx] chartRecentring (weightBody g) (argumentBody g) (inst3 (windowProgram g cap) (succ t) k x)
      (inst3 degreeProgram t (ap3 (demand cap extra) t k x) x) (inst3 degreeProgram (succ t) k x)
      (pairT t x) (pairT (succ t) x) k) :
    Γ ⊢[PRAAx] quadratureOverlap g (windowProgram g cap) degreeProgram (demand cap extra) t k x := by
  have positive := positive_grid g _ (pairT t x) density.andE₁ density.andE₂
  have orders := schedule_orders (Γ := Γ) cap extra t k x
  exact stage_overlap (weightBody g) (argumentBody g) _ _ _ _ (halfDegree cap extra t k x) _ _ _ _ _ k
    (window_guard g cap extra t k x) positive.andE₁ positive.andE₂ hC hcan wide obs orders.andE₁
    orders.andE₂.andE₁ orders.andE₂.andE₂.andE₁ orders.andE₂.andE₂.andE₂ guard rec

#print axioms stage_overlap
#print axioms schedule_orders
#print axioms concrete_overlap

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.WideCapOverlap
