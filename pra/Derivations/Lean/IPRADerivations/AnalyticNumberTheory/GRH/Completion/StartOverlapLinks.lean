import IPRADerivations.AnalyticNumberTheory.GRH.Completion.StartOverlapStage

/-!
# The starting overlap of the continuation: what it asks, and the links that supply it

## Reference

`New/Reduction/Zeros/PrimeError.lean`: lines 60–65 (`primeRemainder`,
`R_q(y) = Σ_{n ≤ y} λ(n)(1/n − 1/y) − log y/φ(q) − c_q`, `c_q = re G_q(1)`), lines 353–357
(`integral_primeRemainder`: `Φ(s) = ∫_1^∞ R_q(y) y^{-s} dy = (G_q(s)/s − c_q)/(s − 1)` for `Re s > 1`).
`Lib/Analytic/Landau.lean`: lines 104–139 (`exists_measure_laplace_eq`: the measure has the density
`K e^{βv} − E(v) e^v ≥ 0` at EVERY `v > 0`; the constant `K` comes from `exists_mul_exp_le` and is
large enough to dominate `E` on the initial range where `E(v) ≤ e^{(β−1)v}` is not known), line 229
(`Ψ(s) = K/(s − β) − Φ(s)`), line 230 (`far_right`: `Ψ = F` for `Re s > β + 2`, `F` the transform of
the measure over the whole range `v > 0`, i.e. `y ≥ 1`).

## 1. What `overlap` asks

The hypothesis `overlap` of `AgreementEndpointModel.anchored_pole_sum_agreement`,
`PoleSumAnchor.anchored_pole_sum_join_contradiction` and
`AnchorMixedSchedule.scheduled_pole_sum_join_contradiction` is
`chartOverlap Q₁ F₀ (k₁ + 2)`: for every Gaussian rational `v` with `|v| ≤ 1`,

    `|Q₁(v/8) − F₀((4 + v)/8)| ≤ 2^-(k₁+2)`.

The data. Base grid `g`: dyadic clock `v_g` (`b = 2^{v_g}`), near order `j` (`θ = j/(2j+2)`,
`β = 1 − θ`), shift `u/v'`, kernel exponent `j_k/w`; configuration `s₀`; `L = blockFloor g s₀` the
cutoff floor of the cofinal near bound; anchor exponent `r` with `2^r ≤ L + 1 ≤ 2·2^r`
(`NodeJoinGrid.dyadic_anchor`). The nodes of the continuation are `n_i = b(L + 1) + i`
(`NodeSourceWindow.fixedGrid`), the points `y_i = n_i/b = L + 1 + i/b ≥ L + 1`.
`k₁ = nodeStageOne g c T P x` is the demand of the stage one, `p₀ = contDemand g c (0, k₁, x)`,
`d₀ = ⌊p₀/5⌋ ∸ 1`, `d₁ = ⌊k₁/5⌋ ∸ 1`, and `N₀ = 2^{2 + ⌊2Av'/u⌋}·2^{v_g + r}` with
`A = 32·tail(cap, 0, p₀, x) + p₀` (`ActualScheduleWindow.windowAt`, `floorAt`).

* `F₀ = buffer w̃ a d₀ N₀ (0, x)`: the Taylor polynomial of the stage-zero window,

      `F₀(ζ) = Σ_{j ≤ d₀} ζ^j·Σ_{i<N₀} w̃_i a_i^j/j! = Σ_{i<N₀} w̃_i·E_{d₀+1}(ζ·a_i)`,   `E_J(t) = Σ_{k<J} t^k/k!`

  (`FinitePolePilotTail.buffer_as_nodes`, `node_at`: exact), with the nonnegative weights
  `w̃_i = ρ_i·(1/n_i)·κ'_i·2^{-ν}` (`NodeJoinMass.nodeJoinWeight`: `ρ_i` the node-source density,
  `κ'_i ≈ (2^r b/n_i)^{σ_0}` the kernel measured from the anchor, `ν = nodeNorm g s₀`) and the
  arguments `a_i = (u/v')·logPoint(n_i, 2^r b, ·) ≈ (u/v')·ln(n_i/(2^r b))`
  (`NodeJoinMass.nodeJoinArgument`).
* `Q₁ = truncatedProduct G₁ H₁ d₁ d₁ d₁`, `G₁ = polarChart K rb q0 r0 Ru Wu Rt Wt c₁ μ d₁` the germ
  of the weighted pole sum about `c₁ = ctr(1, x)` in the chart `z = c₁ + μ·ζ`, and
  `H₁ = lam(1, k₁, x)·anchorGerm κ(x) d₁` (`PoleSumAnchor.anchorFamily`). On the stage path
  `c₁ = σ_1 + r0`, `μ = −(u/v')` (`ModelJoinPath.joinCentre`, `joinScale`).

Plane coordinates. The stage `t` reads `s = σ_t − (u/v')·ζ`, `σ_t = j_k/w − t·u/(2v')`. The point
`ζ = (4 + v)/8` of the stage zero is `s = σ_1 − (u/(8v'))·v`: the closed disk of centre
`σ_1 = j_k/w − u/(2v')` and radius `u/(8v')`. By `margin` (`2(32u + 2)w ≤ j_k`) `σ_0 ≥ 64u + 4`, so
`σ_1 ≥ 64u + 4 − u/(2v')` and the disk lies in `Re s ≥ 64u + 4 − 5u/(8v') ≥ 63u + 4`; its distance
from `s = 1` is at least `63` chart units `u/v'`.

The function identity. With `s = σ_0 − (u/v')·ζ`, `κ'_i·e^{a_i ζ} = 2^{rs}·(n_i/b)^{-s}`, so

    `F₀(ζ) ≈ 2^{-ν}·2^{rs}·F_N(s)`,   `F_N(s) = Σ_{i<N₀} ρ_i·(1/n_i)·(n_i/b)^{-s}`.

`ρ_i·(1/n_i) = (1/b)·(Bar_i/D − R_i)` (`NodeDensityFixedBridge.node_density_share`), with
`Bar_i/D ≈ 2·y_i^{-θ}` and `R_i ≈ R_q(y_i)`, so `F_N(s)` is the quadrature of

    `∫_{L+1}^{Y} (2y^{-θ} − R_q(y))·y^{-s} dy`,   `Y = L + 1 + N₀/b`,

while the reference identity is for the whole range: for `Re s > 1`,
`∫_1^∞ (2y^{-θ} − R_q(y)) y^{-s} dy = 2/(s − β) − Φ(s) = Ψ(s)` (`K = 2`). Hence

    `F₀(ζ) ≈ 2^{-ν}·2^{rs}·(Ψ(s) − Hd_L(s) − Tl_Y(s))`,
    `Hd_L(s) = ∫_1^{L+1} (2y^{-θ} − R_q(y)) y^{-s} dy`,   `Tl_Y(s) = ∫_Y^∞ …`.

**The head.** `Hd_L` is an entire function, not identically zero unless the density vanishes on
`[1, L + 1)`, and nothing makes `2^{rs}·Hd_L(s) = ∫_1^{L+1} (…)·(y/2^r)^{-s} dy` small at the far-right
centres (the range `y < 2^r` carries `(2^r/y)^{Re s}`). The germ program of the consumers is (rational
pole sum) × (exponential germ): it is a germ of `2^{-ν}·2^{rs}·Ψ(s)` and contains no head. So
`overlap`, as stated for that program, is the true starting agreement only when `L(x) = 0` (nodes
from `y = 1`, `r = 0`). But `L = blockFloor g s₀ = cutoffWithPlaces s₀ (j + 1)` is
`cutoffFloor + 2^(…) ≥ 1` at every datum (`PrimeRemainderCofinalPlaces.cutoffWithPlaces`), so the
first node of the continuation is `y₀ = L + 1 ≥ 2` and `r ≥ 1`, always. The reference has no head
because its measure covers every `v > 0` with a large `K`; the finite barrier has `K = 2` fixed
(`Bar/D ≥ 2·y^{-j/w}`) and the nodes start above the floor of the near bound. The function continued
by the window is `2^{-ν}·2^{rs}·(Ψ − Hd_L)`, and the stage germs have to be those of that function
(the product program minus a germ of the anchored head, an exponential sum over the nodes
`b ≤ n < b(L + 1)` with the signed weights `(1/b)(Bar/D − R)`;
`AgreementEndpointNode.germ_join_agreement` accepts any germ program). No module defines the head.

## 2. The chain at one point, link by link

Point `v`, `ζ₁ = v/8`, `ζ₀ = (4 + v)/8`, `s = σ_1 − (u/(8v'))v`, `z = s + r0`.

**Model side.**
* (m1) `Q₁(ζ₁) ≈ G₁(ζ₁)·H₁(ζ₁)`: `AnchorGermProduct.product_tail` (error `d₁·Ag·Ah/2^{d₁+1}`, caps
  on `|ζ| ≤ R`, `R ≥ 2`). EXISTS.
* (m2) `G₁(ζ₁) ≈ polarModel(c₁ + μζ₁)`: `PoleSumChart.polar_chart_error` (error `A/(e·J^{d₁+1})`).
  EXISTS. (m1), (m2) are joined in `StartOverlapModel.model_point`.
* (m3) `polarModel = chartModel` (`Ψ`): `PoleSumAlgebra.regular_eq_reference`, EXISTS, under
  `κ ≐ G(r1)`, `q0 = G(r0)` (root-sum values at `s = 1`, `s = 0`), the weights of the root lists and
  the separations (`StartOverlapModel.far_link_of_chart`).
* (anchor) `H₁(ζ₁) ≈ 2^{-ν}·2^{rs}`: MISSING. `lam = scheduleScalar κ lam0 Rk pk` has a free `lam0`,
  and `κ` is a free program (meant to be `AnchorGermTable.anchorRate u v' r ℓ` with a rational `ℓ`
  for `ln 2`); no theorem compares `ℓ` with `ln 2` (`AnchorGermTable`, module doc), none ties `lam0`
  to `2^{rσ_0 − ν}`, and no term for `2^{rs}` is compared with the anchored kernels. Statement
  missing: for `|v| ≤ 1`, `|lam(1)·Σ_{j ≤ d₁} (κv/8)^j/j! − 2^{-ν}·P(s)| ≤ ε`, `P(s)` a sample of the
  power name of `(2^r)^{s}`. (For `r = 0` the factor is the constant `2^{-ν}`.)

**Window side.**
* (a1) `F₀(ζ₀) = Σ_i w̃_i·E_{d₀+1}(ζ₀ a_i)`: `FinitePolePilotTail.buffer_as_nodes`. EXISTS (exact).
* (a2) `κ'_i·E_{d₀+1}(ζ₀ a_i) ≈ 2^{rs}·(n_i/b)^{-s}` at a Gaussian rational `ζ₀`: MISSING. Pieces:
  the real half step `ζ = 1/2` (`WindowLogNode.node_comparison`, `WindowLogFactor.factor_close`,
  `KernelExpLog.shift_of_log`: the recentring of the stages); the kernel times a Mellin power at a
  complex exponent, `KernelShiftPower.kernel_mellin_power`, summed in
  `KernelShiftBridge.window_shifted_bridge` (single-source grid, unanchored kernel); the harmonic
  argument against the named logarithm, `PrimeRemainderDyadicLaplaceLogNode.log_against_name`.
  Missing: the truncated exponential of `ζ₀·a_i` against the Mellin power name
  `point(p, ·, n_i, 2^r b)` at the exponent `(u/v')ζ₀`, and the change of base `2^r b → b`
  (`(n_i/(2^r b))^{-s} = 2^{rs}(n_i/b)^{-s}` for power names).
* (b) `ρ_i·(1/n_i) = Bar_i/(bD) − R_i`: `WindowBridgeNodeSource.node_source_bridge`,
  `NodeDensityFixedBridge.node_density_share`, EXIST (inputs `nodeReady`, `movingPower`, derived on
  the window in `NodeSourceWindow`); against one frozen source,
  `NodeDensityFixedBridge.node_density_bridge_frozen` (`5·2^{-ρ}` per node, free-field lower bounds
  growing with the node cutoff). Not summed over the window against multipliers.
* (c) closed forms on a single-source grid with first node `a₀` (`lo = a₀/b`, `hi = (a₀+N)/b`),
  multiplier the Mellin power `μ_i ≈ y_i^{-s}`: barrier,
  `BridgeGuardsPowerCap.barrier_window_capped`: `≈ 2(lo^{1−θ−s} − hi^{1−θ−s})/(s − β)`; logarithm,
  `BridgeGuardsLogWindow.log_window_checked`: `≈ (1/φ)·Φ|_{lo}^{hi} + (c₊/F)[y^{1−s}/(1−s)]_{lo}^{hi}`;
  centre, `KernelShiftCentre.centre_closed_form`: `≈ (c₋/F)(hi^{1−s} − lo^{1−s})/(1 − s)`. EXIST.
  At `lo = 1`, `hi → ∞` they are `K/(s − β)` (`K = 2`), `1/(φ(s − 1)²) + c₊/(F(s − 1))` and
  `c₋/(F(s − 1))`, i.e. `FarRightValue.explicitPart` with `κ_w = (c₊ − c₋)/F`. MISSING: the boundary
  terms (the sampled power at `lo = 1` is not identified with `1`; no bound of the `hi` terms), and
  for the continuation `lo = L + 1`: the three brackets of `FarRightPoint` (module doc).
* (d) prime part: `Σ_i μ_i·normalizedPrefix_i` is literally the prime Mellin quadrature
  (`WindowBridgeSum.window_mellin_bridge`); against the Dirichlet side:
  `DecayGridConcrete.mellin_against_twisted_concrete` (`b < a ≤ 3b`, tables),
  `WideRightConcrete.mellin_against_twisted_wide` (`b < a ≤ S·b`, names),
  `WindowBridgeWide.window_against_names_wide`. EXIST, but only on the Mellin grid of the point
  (`wideGrid`, `decayGrid`: offset `0`, clock `decayClock q a b j H m`, source cutoff `E^b`, centres
  `0`, near order `0`); the general form `WideRightSchedule.mellin_against_names_wide_scheduled` asks
  `zeroOffset` and equations for the grid clock, the mesh and the cutoff. MISSING: the prime
  quadrature on the grid of the continuation (clock `v_g`, node sources) against that of the Mellin
  grid.
* (e) Dirichlet side = root sums: `FarRightPrincipalReduced.far_right_point_reduced`
  (`|chartModel(z) − windowSide K β κ f s Q_d| ≤ (1 + b⁴(…))/2^m` at a vertex), from
  `FarRightLinks.window_link`, `table_link`, `FarRightPrincipalLink.principal_link`,
  `FarRightPrincipalName.name_table_strip`, `FarRightValue.far_right_value`. EXISTS only for
  `2b ≤ a ≤ 3b` (`2 ≤ Re s ≤ 3`), with parameter inequalities for which no choice is constructed.
  The disk of the stage one is in `Re s ≥ 63u + 4 ≥ 67`. There: names only (`a ≤ S·b`); names against
  tables only for `a ≤ 3b` (`StageOneOverlapLogDerivative.logarithmic_derivative_against_progression`);
  tables against roots only for `2b ≤ a ≤ 4b` (`TubeMarksRightStrip.right_strip_log_derivative`).
  MISSING at the disk.
* (f) the constant. The window's centre is `c_i/F_i`, the rounding to the denominator `F_i` of
  `re (PrimeRemainderCenterObservation.center t q d J T)`,

      `center = (Σ_{i ≤ count q} (retainedObservation(q·d, twist_i) − baseObservation(q, i)) − 1)/φ(q)`,

  the observations being `logDerivativeAtOne` (`P'/P` at `s = 1`) of the retained tables of the
  levels `q·d`, `q` and of the pole-corrected principal table: the finite `G_q(1)` of the reference,
  through the tables. Node against frozen centre: `NodeDensityFixedSource.fixed_centre_close`; cap:
  `NodeJoinCap.moving_centre_cap`. The model asks `κ ≐ logMean f (rootSum Ru r1) (rootSum Rt r1)`
  (`regular_eq_reference`, `hκ`), the same number through the ROOT lists, with
  `f = succ (count q) = φ(q)` (`RetainedCharacterCardinality.augmented_count_eq_totient`). MISSING:
  `|re center − logMean f (rootSum Ru r1) (rootSum Rt r1)| ≤ ε` (tables against root sums at
  `s = 1`, outside `2b ≤ a ≤ 4b`; for the principal table only germs about `s = 1` exist,
  `PrincipalPoleGerm`, `PrincipalPoleGlue`). The far-right identity itself does not constrain `κ`
  (it enters both sides through `explicitPart`); the join does, through (c).

## 3. What is formalized

`StartOverlapPoint.start_point_join`: the join at one point as metric algebra, with the head
displayed: `|Q₁(ζ₁) − (F₀(ζ₀) + Av·Hd)| ≤ (ε₁ + BΨ·ε₃ + BA·(ε₄ + ε₅) + ε₆)/D` from `model` (m1, m2),
`anchor`, `far` ((m3), (e), (d)), `cut` (`S ≈ T + Hd`: (b), (c)), `window` ((a1), (a2));
`start_point_overlap`: with `head` (`|Av·Hd| ≤ ε₇/D`) and `pay`, the body of `chartOverlap`.
`StartOverlapModel`: (m1)–(m3) joined. `StartOverlapStage.stage_one_overlap`: the overlap of a
truncated product against any polynomial, the model side discharged. Here:

* `anchored_start_overlap`: **the hypothesis `overlap` of the consumers, verbatim**, from
  `stage_one_overlap` at the stage-one germ of the anchored pole-sum model (the final `example`
  feeds it to `PoleSumAnchor.anchored_pole_sum_join_contradiction`).

Not proved here (the complete list of hypotheses of `anchored_start_overlap`):
(existing suppliers) `he`, `hF`, `hJ`, `hV`, `apart`, `bnd`, `hμ`, `reachJ`, `hR`, `capG`
(`PoleSumStage.polar_radius_cap`), `capH` (`PoleSumAnchor.anchor_scaled_cap`), `hD`, `payModel`,
`pay`, `bΨ`, `bA`;
(missing links, at the generic point of the disk) `anchor`; `far` (exists on `2 ≤ Re s ≤ 3` only);
`cut`; `window`; `head`. With `Hd := S − T` the link `cut` is an identity and `head` says that the
transform over the nodes of the continuation is the window side over the whole range `y ≥ 1`. That
is not an identity of the reference proof when `L ≥ 1`, and `L ≥ 1` always (section 1): `head` is
not a missing lemma but the place where the germ program of the consumers has to change. The
theorem applies as it stands only to a window that starts at `y = 1`.
-/

set_option autoImplicit false
set_option maxHeartbeats 3200000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.StartOverlapLinks

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.SequenceComposition (length)
open GaussianCoefficientNameBounds (unit)
open GaussianRationalHorner (evaluate qadd qmul)
open GaussianRationalMetric (bounded distanceBounded)
open PrimeRemainderDyadicLaplaceQuadrature (Grid)
open PrimeRemainderPairedSourceConfiguration (Inputs)
open PrimeRemainderLaplaceCoefficientBuffer (buffer)
open ActualScheduleClock (degreeProgram)
open ActualScheduleWindow (windowProgram)
open FinitePolePilotChain (diskCap)
open FinitePolePilotTransfer (chartOverlap)
open ChartRecentringGuard (constantCap)
open ContinuationAssembly (contDemand)
open NodeJoinMass (nodeJoinStage nodeJoinWeight nodeJoinArgument nodeNorm)
open NodeJoinTop (nodeStageOne)
open AnchorGermProduct (truncatedProduct)
open PoleSumAlgebra (polarModel)
open PoleSumChart (polarApart polarBounds polarRadius polarChart)
open PoleSumAnchor (anchorFamily anchor_family_at anchor_scaled_length)
open StartOverlapStage (diskContext newPoint oldPoint stage_one_overlap)

variable {n : ℕ} {Γ : List (Fm PTm n)}

/-- The degree `d₁ = ⌊k₁/5⌋ ∸ 1` of the stage one. -/
abbrev oneDegree (g : Grid) (c T P : PTm 1) (x : PTm n) : PTm n :=
  inst3 degreeProgram (succ zero) (nodeStageOne g c T P x) x

/-- The factor germ `H₁ = lam(1, k₁, x)·anchorGerm κ(x) d₁` of the stage one. -/
abbrev oneAnchor (g : Grid) (c T P κ : PTm 1) (lam : PTm 3) (x : PTm n) : PTm n :=
  inst3 (anchorFamily κ lam) (succ zero) (nodeStageOne g c T P x) x

/-- The Taylor polynomial `F₀` of the stage-zero window at the demand `D(0, k₁, x)`. -/
abbrev zeroWindow (g : Grid) (s₀ : Inputs) (c T P : PTm 1) (x : PTm n) : PTm n :=
  buffer (nodeJoinWeight (nodeNorm g s₀) g s₀ c T P) (nodeJoinArgument g s₀ c T P)
    (inst3 degreeProgram zero (ap3 (contDemand g c) zero (nodeStageOne g c T P x) x) x)
    (inst3 (windowProgram (nodeJoinStage g s₀ c T P) (constantCap c)) zero
      (ap3 (contDemand g c) zero (nodeStageOne g c T P x) x) x)
    (pairT zero x)

/-- The value of the pole sum at the generic point `c₁ + μ·v/8` of the stage-one disk. -/
abbrev oneModel (K rb q0 r0 Ru Wu Rt Wt μ : PTm 1) (ctr : PTm 2) (x : PTm n) : PTm (n+1) :=
  polarModel (Syn.shift (inst1 K x)) (Syn.shift (inst1 rb x)) (Syn.shift (inst1 q0 x))
    (Syn.shift (inst1 r0 x)) (Syn.shift (inst1 Ru x)) (Syn.shift (inst1 Wu x)) (Syn.shift (inst1 Rt x))
    (Syn.shift (inst1 Wt x))
    (qadd (Syn.shift (inst2 ctr (succ zero) x)) (qmul (Syn.shift (inst1 μ x)) newPoint))

/-- **The hypothesis `overlap` of the anchored pole-sum endpoints**, from the links at the generic
point of the stage-one disk. `Av`: the anchor value; `S`: the window side over the whole range;
`Tr`: the transform over the nodes; `Hd`: the head. -/
theorem anchored_start_overlap (g : Grid) (s₀ : Inputs) (c T P : PTm 1)
    (K rb q0 r0 Ru Wu Rt Wt μ κ : PTm 1) (ctr : PTm 2) (lam : PTm 3)
    (x e F M J U V R Ag Ah ε₁ ε₃ ε₄ ε₅ ε₆ ε₇ BΨ BA D : PTm n) (Av S Tr Hd : PTm (n+1))
    -- the model side (existing suppliers)
    (he : Γ ⊢[PRAAx] le one e) (hF : Γ ⊢[PRAAx] le one F) (hJ : Γ ⊢[PRAAx] le two J)
    (hV : Γ ⊢[PRAAx] le one V)
    (apart : Γ ⊢[PRAAx] polarApart (inst1 rb x) (inst1 r0 x) (inst1 Ru x) (inst1 Rt x)
      (inst2 ctr (succ zero) x) e F)
    (bnd : Γ ⊢[PRAAx] polarBounds (inst1 K x) (inst1 q0 x) (inst1 Ru x) (inst1 Wu x) (inst1 Rt x)
      (inst1 Wt x) M)
    (hμ : Γ ⊢[PRAAx] bounded (inst1 μ x) U V) (reachJ : Γ ⊢[PRAAx] le (U*one*(J*F)) (e*(V*num 8)))
    (hR : Γ ⊢[PRAAx] le (two*one) R)
    (capG : Γ ⊢[PRAAx] diskCap
      (polarChart (inst1 K x) (inst1 rb x) (inst1 q0 x) (inst1 r0 x) (inst1 Ru x) (inst1 Wu x)
        (inst1 Rt x) (inst1 Wt x) (inst2 ctr (succ zero) x) (inst1 μ x) (oneDegree g c T P x))
      R one Ag one)
    (capH : Γ ⊢[PRAAx] diskCap (oneAnchor g c T P κ lam x) R one Ah one)
    -- the common denominator and the two payments
    (hD : Γ ⊢[PRAAx] le one D)
    (payModel : Γ ⊢[PRAAx] le
      ((Ah*polarRadius (inst1 Ru x) (inst1 Rt x) F M*((one*one)*unit (succ (oneDegree g c T P x)))+
          monus (oneDegree g c T P x+oneDegree g c T P x) (oneDegree g c T P x)*(Ag*Ah)*
            (e*pw J (succ (oneDegree g c T P x))))*D)
      (ε₁*(e*pw J (succ (oneDegree g c T P x))*((one*one)*unit (succ (oneDegree g c T P x))))))
    (pay : Γ ⊢[PRAAx] le ((ε₁+BΨ*ε₃+BA*(ε₄+ε₅)+ε₆+ε₇)*unit (nodeStageOne g c T P x+two)) (one*D))
    -- the caps and the links at the generic point of the disk
    (bΨ : diskContext Γ ⊢[PRAAx] bounded (oneModel K rb q0 r0 Ru Wu Rt Wt μ ctr x) (Syn.shift BΨ) one)
    (bA : diskContext Γ ⊢[PRAAx] bounded Av (Syn.shift BA) one)
    (anchor : diskContext Γ ⊢[PRAAx] distanceBounded
      (evaluate (Syn.shift (oneAnchor g c T P κ lam x)) newPoint) Av (Syn.shift ε₃) (Syn.shift D))
    (far : diskContext Γ ⊢[PRAAx] distanceBounded (oneModel K rb q0 r0 Ru Wu Rt Wt μ ctr x) S
      (Syn.shift ε₄) (Syn.shift D))
    (cut : diskContext Γ ⊢[PRAAx] distanceBounded S (qadd Tr Hd) (Syn.shift ε₅) (Syn.shift D))
    (window : diskContext Γ ⊢[PRAAx] distanceBounded (qmul Av Tr)
      (evaluate (Syn.shift (zeroWindow g s₀ c T P x)) oldPoint) (Syn.shift ε₆) (Syn.shift D))
    (head : diskContext Γ ⊢[PRAAx] bounded (qmul Av Hd) (Syn.shift ε₇) (Syn.shift D)) :
    Γ ⊢[PRAAx] chartOverlap
      (truncatedProduct
        (polarChart (inst1 K x) (inst1 rb x) (inst1 q0 x) (inst1 r0 x) (inst1 Ru x) (inst1 Wu x)
          (inst1 Rt x) (inst1 Wt x) (inst2 ctr (succ zero) x) (inst1 μ x)
          (inst3 degreeProgram (succ zero) (nodeStageOne g c T P x) x))
        (inst3 (anchorFamily κ lam) (succ zero) (nodeStageOne g c T P x) x)
        (inst3 degreeProgram (succ zero) (nodeStageOne g c T P x) x)
        (inst3 degreeProgram (succ zero) (nodeStageOne g c T P x) x)
        (inst3 degreeProgram (succ zero) (nodeStageOne g c T P x) x))
      (buffer (nodeJoinWeight (nodeNorm g s₀) g s₀ c T P) (nodeJoinArgument g s₀ c T P)
        (inst3 degreeProgram zero (ap3 (contDemand g c) zero (nodeStageOne g c T P x) x) x)
        (inst3 (windowProgram (nodeJoinStage g s₀ c T P) (constantCap c)) zero
          (ap3 (contDemand g c) zero (nodeStageOne g c T P x) x) x)
        (pairT zero x)) (nodeStageOne g c T P x+two) := by
  have hH : Γ ⊢[PRAAx] length (inst3 (anchorFamily κ lam) (succ zero) (nodeStageOne g c T P x) x) ≐
      succ (inst3 degreeProgram (succ zero) (nodeStageOne g c T P x) x) := by
    rw [anchor_family_at]
    exact anchor_scaled_length _ _ _
  exact stage_one_overlap (inst1 K x) (inst1 rb x) (inst1 q0 x) (inst1 r0 x) (inst1 Ru x) (inst1 Wu x)
    (inst1 Rt x) (inst1 Wt x) (inst2 ctr (succ zero) x) (inst1 μ x) (oneDegree g c T P x)
    (oneAnchor g c T P κ lam x) (zeroWindow g s₀ c T P x) (nodeStageOne g c T P x+two) e F M J U V R Ag Ah
    ε₁ ε₃ ε₄ ε₅ ε₆ ε₇ BΨ BA D Av S Tr Hd he hF hJ hV apart bnd hμ reachJ hH hR capG capH hD payModel pay
    bΨ bA anchor far cut window head

/-- The conclusion of `anchored_start_overlap` is the hypothesis `overlap` of
`PoleSumAnchor.anchored_pole_sum_join_contradiction` (a check of the statement; the model bound and
the cap radius of this module are named `Mw`, `Rc` here). -/
example (g : Grid) (s₀ : Inputs) (M c T P : PTm 1) (phase : PTm 2)
    (K rb q0 r0 Ru Wu Rt Wt μ κ : PTm 1) (ctr : PTm 2) (lam : PTm 3)
    (x B Q z e F Mw U V J Ag Ah b eT Uk Vk R Λ Rc ε₁ ε₃ ε₄ ε₅ ε₆ ε₇ BΨ BA D : PTm n) (φ : Fm PTm n)
    (Av S Tr Hd : PTm (n+1)) : True := by
  have ov := @anchored_start_overlap n Γ g s₀ c T P K rb q0 r0 Ru Wu Rt Wt μ κ ctr lam x e F Mw J U V Rc
    Ag Ah ε₁ ε₃ ε₄ ε₅ ε₆ ε₇ BΨ BA D Av S Tr Hd
  have _chk := fun a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 a15 a16 a17 a18 a19 a20 a21 =>
    PoleSumAnchor.anchored_pole_sum_join_contradiction (Γ := Γ) g s₀ M c T P phase K rb q0 r0 Ru Wu Rt Wt
      μ κ ctr lam x B Q z e F Mw U V J Ag Ah b eT Uk Vk R Λ φ
      (overlap := ov a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 a15 a16 a17 a18 a19 a20 a21)
  trivial

#print axioms anchored_start_overlap

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.StartOverlapLinks
