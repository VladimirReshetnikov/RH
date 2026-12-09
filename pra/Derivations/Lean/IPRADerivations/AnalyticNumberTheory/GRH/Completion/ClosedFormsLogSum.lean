import IPRADerivations.AnalyticNumberTheory.GRH.Completion.ClosedFormsBarrierWindow
import IPRADerivations.AnalyticNumberTheory.GRH.Primes.Windows.PrimeRemainderDyadicLaplaceLogNode

/-!
# The Mellin-weighted logarithm sum of a window, reduced to the power-times-log quadrature

Notation of `ClosedFormsBarrierSum` and `WindowBridgeNode`: a grid `g` at the datum `x`,
`b = 2^v`, the nodes `a_i = b + o + i`, `a₀ = start g x`, the Mellin multiplier
`μ_i = point(p, Z, B, a_i, b) ≈ y_i^{z/B}` with `Z = z/B + 1` (`shifted z B`), the modulus `q`,
`h = φ(q)`, the horizon `H` and `F = H!`, the mesh `m = meshFactor(p_log, v)`, the positive centre
`c₊`, and the log share
`logShare_i = (fractionalLog_i + h·c₊)/(b·h·F)` with `fractionalLog_i/F = H_{a_i m} − H_{b m}`
(`ℓ_i = logPoint(a_i, b, m, H)`). Write `panel_i = (1/b)·μ_i`, `t = p_log ∸ v` and
`L_t(a/b)` for the sample at the clock `t` of the named logarithm of `a/b`.

## Results (arbitrary terms, arbitrary context)

* `node_split`: `μ_i·logShare_i = (1/h)·panel_i·ℓ_i + (c₊/F)·panel_i` (exact);
* `log_node`: `|(1/h)·panel_i·ℓ_i − (1/h)·panel_i·L_t(a_i/b)| ≤ 8K/(b·2^t)` from the cap `K` of the
  Mellin power name at the node and the harmonic horizon `m·(a_i + b) ≤ H`
  (`PrimeRemainderDyadicLaplaceLogNode.log_against_name`);
* `log_window`: from those node guards for `i < N`, the **power-times-log quadrature**
  `logQuadrature` (below) and the inputs of `dyadic_mellin_power` at the exponent `Z/B`:

      |Σ_{i<N} μ_i·logShare_i − ((1/h)·Φ|_{lo}^{hi} + (c₊/F)·[y^{Z/B}/(Z/B)]_{lo}^{hi})| ≤ explicit,

  where `Φ(y) = y^{Z/B}·(L(y)/(Z/B) − 1/(Z/B)²)` (`logPrimitive`, read with the power name
  `point(p, Z + B, B, ·)` and the inverse `inverse Z B = B/Z`), `lo = a₀/b`, `hi = (a₀+N)/b`.
  With `z/B = −s`: `Z/B = 1 − s`, `Φ = y^{1−s}(log y/(1−s) − 1/(1−s)²)` and the centre term is
  `(c₊/F)·(hi^{1−s} − lo^{1−s})/(1−s)`; over `[1, ∞)` (`Re s > 1`) these give `1/(s−1)²` and
  `c₊/(F(s−1))`.

## The missing lemma

`logQuadrature p Z B t a b N E D` (a hypothesis of `log_window`):

    |Σ_{i<N} (1/b)·point(p, Z, B, a+i, b)·L_t((a+i)/b) − (Φ((a+N)/b) − Φ(a/b))| ≤ E/D,

the analogue of `PrimeRemainderMellinPowerSum.dyadic_mellin_power` for the integrand
`y^{Z/B−1}·log y` (Riemann sum of `y^{c}·log y` against its primitive
`y^{c+1}(log y/(c+1) − 1/(c+1)²)`, `c + 1 = Z/B ≠ 0`). It is the only open input of the logarithm
closed form; a proof would follow `PrimeRemainderMellinPowerCell.primitive_cell` (one cell: the
increment of `Φ` against `(1/b)·y^{c}·L(y)`, with the curvature of `y^{c+1}L(y)` and the clock
errors) and the telescoping `GaussianRationalParameterTelescope.local_error`.

Not proved here: `logQuadrature`; the cap `K` (as in `ClosedFormsBarrierWindow`); the remaining
hypotheses are the displayed checkable guards.
-/

set_option autoImplicit false
set_option maxHeartbeats 1600000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.ClosedFormsLogSum

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Analysis.Products (fact)
open LeanProofs.IPRA.AnalyticNumberTheory.Totient (phi)
open CenteredGeometricPrimeModelGuard (totient_positive)
open GaussianCoefficientNameBounds (unit unit_positive)
open GaussianDominantPairAlgebra (radiusPoint radius_bounded radius_multiply radius_congr)
open GaussianEulerIncompleteFactorialDenominator (radius_add_same radius_rescale)
open GaussianEulerIntegrandName (powerF)
open GaussianEulerPowerIncrement (point)
open GaussianGammaEulerHeadShift (shifted)
open GaussianNamedDifferenceQuotient (separated inverse)
open GaussianRationalDistanceOrder (distance_congr distance_symmetric distance_radius_mono)
open GaussianRationalHorner (qadd qmul positive_product)
open GaussianRationalMetric (qsub distanceBounded bounded)
open GaussianRationalPowerAlgebra (qmul_commutative)
open GaussianRationalRoundedPower (distance_mul_left distance_mul_left_one)
open GaussianRationalSyntheticDivision (qadd_congr qmul_congr)
open GaussianReciprocalHorner (qmul_associative)
open PrimeRemainderDyadicCutoffBound (meshFactor)
open PrimeRemainderDyadicLaplaceLogNode (logPoint log_against_name)
open PrimeRemainderDyadicLaplaceQuadrature (Grid nodeDen nodeNum meshScale)
open PrimeRemainderFractionalHarmonicLog (fractionalLog)
open PrimeRemainderMellinPowerCell (panel)
open PrimeRemainderMellinPowerSum (panelBody quadrature primitiveDiff cost dyadic_mellin_power)
open SignedGammaWindowSelection.Grid (scalarAt subst_scalarAt)
open WindowBridgeNode (logShare)
open WindowBridgeSum (times mellinBody mellinPower times_at log_body_at)
open ClosedFormsBarrierSum (start start_node mellin_body_at)
open ClosedFormsBarrierWindow (capAt)
open ClosedFormsBarrierNode (mellinData)

variable {n : ℕ} {Γ : List (Fm PTm n)}

/-! ### The power-times-log quadrature (the missing lemma, stated) -/

/-- The body `(1/b)·point(p, Z, B, a+i, b)·L_t((a+i)/b)`, read at `logDatum p Z B t a b`. -/
def namedBody : PTm 2 :=
  qmul (panel (fstT (var 1)) (fstT (sndT (var 1))) (fstT (sndT (sndT (var 1)))) (fstT (sndT (sndT (sndT (sndT (var 1)))))+var 0)
      (sndT (sndT (sndT (sndT (sndT (var 1)))))))
    (GaussianPositiveRationalLogarithm.sample (fstT (sndT (sndT (sndT (var 1))))) (fstT (sndT (sndT (sndT (sndT (var 1)))))+var 0)
      (sndT (sndT (sndT (sndT (sndT (var 1)))))))

def logDatum (p Z B t a b : PTm n) : PTm n := pairT p (pairT Z (pairT B (pairT t (pairT a b))))

/-- `Φ(a/b) = (a/b)^{Z/B}·(L_t(a/b)/(Z/B) − 1/(Z/B)²)`. -/
def logPrimitive (p Z B t a b : PTm n) : PTm n :=
  qmul (point p (shifted Z B) B a b)
    (qsub (qmul (inverse Z B) (GaussianPositiveRationalLogarithm.sample t a b)) (qmul (inverse Z B) (inverse Z B)))

def logPrimitiveDiff (p Z B t a b N : PTm n) : PTm n := qsub (logPrimitive p Z B t (a+N) b) (logPrimitive p Z B t a b)

/-- **The power-times-log quadrature** (open): the Riemann sum of `y^{Z/B−1}·L(y)` over the window
against its primitive. -/
def logQuadrature (p Z B t a b N E D : PTm n) : Fm PTm n :=
  distanceBounded (GaussianRationalFiniteSum.sum namedBody N (logDatum p Z B t a b))
    (logPrimitiveDiff p Z B t a b N) E D

theorem named_at (p Z B t a b i : PTm n) :
    Γ ⊢[PRAAx] inst2 namedBody i (logDatum p Z B t a b) ≐
      qmul (panel p Z B (a+i) b) (GaussianPositiveRationalLogarithm.sample t (a+i) b) := by
  let X := logDatum p Z B t a b
  have t1 := snd_pair (Γ := Γ) p (pairT Z (pairT B (pairT t (pairT a b))))
  have t2 := t1.sndE
  have t3 := t2.sndE
  have t4 := t3.sndE
  ipra_congr (qmul (panel (var 1) (var 2) (var 3) (var 5+var 0) (var 6))
      (GaussianPositiveRationalLogarithm.sample (var 4) (var 5+var 0) (var 6)) : PTm 7) with
    [.eqRefl i,(fst_pair _ _ : Γ ⊢[PRAAx] fstT X ≐ p),t1.fstE,t2.fstE,t3.fstE,t4.fstE,t4.sndE]
    using [namedBody,logDatum,inst2,panel,point,GaussianPositiveRationalLogarithm.sample]

/-! ### The grid quantities -/

def tot (g : Grid) (x : PTm n) : PTm n := phi (scalarAt g.source.modulus x)
def horizonFact (g : Grid) (x : PTm n) : PTm n := fact (scalarAt g.source.horizon x)
def logClockOf (g : Grid) (x : PTm n) : PTm n := monus (scalarAt g.logClock x) (scalarAt g.gridClock x)
def nodeLog (g : Grid) (i x : PTm n) : PTm n :=
  logPoint (nodeNum g i x) (nodeDen g x) (meshScale g x) (scalarAt g.source.horizon x)
def nodePanel (g : Grid) (p z B : PTm 1) (i x : PTm n) : PTm n :=
  qmul (radiusPoint one (nodeDen g x)) (mellinPower g p z B i x)
def logPart (g : Grid) (p z B : PTm 1) (i x : PTm n) : PTm n :=
  qmul (radiusPoint one (tot g x)) (qmul (nodePanel g p z B i x) (nodeLog g i x))
def centrePart (g : Grid) (p z B : PTm 1) (i x : PTm n) : PTm n :=
  qmul (radiusPoint (scalarAt g.centerPos x) (horizonFact g x)) (nodePanel g p z B i x)

def logTerm (g : Grid) (p z B : PTm 1) : PTm 2 := times (mellinBody g p z B) (WindowBridgeSum.logBody g)
def logPartBody (g : Grid) (p z B : PTm 1) : PTm 2 := logPart g p z B (var 0) (var 1)
def centrePartBody (g : Grid) (p z B : PTm 1) : PTm 2 := centrePart g p z B (var 0) (var 1)

/-- The exponent `Z = z/B + 1` of the panels, and `B`, at the datum. -/
def panelZ (z B : PTm 1) (x : PTm n) : PTm n := shifted (scalarAt z x) (scalarAt B x)

def centreDatum (g : Grid) (p z B : PTm 1) (x : PTm n) : PTm n :=
  pairT (radiusPoint (scalarAt g.centerPos x) (horizonFact g x))
    (PrimeRemainderMellinPowerSum.data (scalarAt p x) (panelZ z B x) (scalarAt B x) (start g x) (nodeDen g x))

def logPartDatum (g : Grid) (p z B : PTm 1) (x : PTm n) : PTm n :=
  pairT (radiusPoint one (tot g x))
    (logDatum (scalarAt p x) (panelZ z B x) (scalarAt B x) (logClockOf g x) (start g x) (nodeDen g x))

def logBudget (K : PTm n) : PTm n := one*((one*K)*num 8)
def logScale (g : Grid) (x : PTm n) : PTm n := (nodeDen g x*one)*unit (logClockOf g x)

/-- The node guards of the log sum: the cap and the harmonic horizon. -/
def logGuardAt (g : Grid) (z B : PTm 1) (i x K : PTm n) : Fm PTm n :=
  capAt g z B i x K ⋏
    le (RationalHarmonicInterval.horizon (nodeNum g i x) (nodeDen g x) (meshScale g x)) (scalarAt g.source.horizon x)

def logGuards (g : Grid) (z B : PTm 1) (N x K : PTm n) : Fm PTm n :=
  .all (lt (var 0) (Syn.shift N) ⟶ logGuardAt g z B (var 0) (Syn.shift x) (Syn.shift K))

ipra_subst tot [subst_scalarAt]
ipra_subst horizonFact [subst_scalarAt]
ipra_subst logClockOf [subst_scalarAt]
ipra_subst panelZ [subst_scalarAt]
ipra_subst logDatum
ipra_subst centreDatum [ClosedFormsBarrierSum.start, nodeDen, subst_scalarAt]
ipra_subst logPartDatum [ClosedFormsBarrierSum.start, nodeDen, subst_scalarAt]
ipra_subst logBudget
ipra_subst logScale [nodeDen, subst_scalarAt]

theorem log_term_at (g : Grid) (p z B : PTm 1) (i x : PTm n) :
    inst2 (logTerm g p z B) i x = qmul (mellinPower g p z B i x) (logShare g i x) := by
  rw [logTerm,times_at,mellin_body_at,log_body_at]

theorem log_part_at (g : Grid) (p z B : PTm 1) (i x : PTm n) :
    inst2 (logPartBody g p z B) i x = logPart g p z B i x := by
  simp [inst2,logPartBody,logPart,nodePanel,nodeLog,tot,mellinPower,point,nodeNum,nodeDen,meshScale,
    subst_scalarAt,logPoint,PrimeRemainderFractionalHarmonicLog.fractionalLog,PrimeRemainderDyadicCutoffBound.meshFactor]

theorem centre_part_at (g : Grid) (p z B : PTm 1) (i x : PTm n) :
    inst2 (centrePartBody g p z B) i x = centrePart g p z B i x := by
  simp [inst2,centrePartBody,centrePart,nodePanel,horizonFact,mellinPower,point,nodeNum,nodeDen,subst_scalarAt]

/-! ### The exact split of one node -/

/-- `(G + h·c)/(b·h·F) = (1/b)·((1/h)·(G/F) + c/F)`. -/
theorem share_split (b h F G c : PTm n) (hb : Γ ⊢[PRAAx] le one b) (hh : Γ ⊢[PRAAx] le one h)
    (hF : Γ ⊢[PRAAx] le one F) :
    Γ ⊢[PRAAx] radiusPoint (G+h*c) (b*h*F) ≐
      qmul (radiusPoint one b) (qadd (qmul (radiusPoint one h) (radiusPoint G F)) (radiusPoint c F)) := by
  have hFh := positive_product _ _ hF hh
  have first : Γ ⊢[PRAAx] qmul (radiusPoint one h) (radiusPoint G F) ≐ radiusPoint G (F*h) :=
    (radius_multiply one h G F hh hF).eqTrans (radius_congr (by ipra_ring) (by ipra_ring))
  have second : Γ ⊢[PRAAx] radiusPoint c F ≐ radiusPoint (c*h) (F*h) := (radius_rescale c F h hF hh).eqSymm
  have inner : Γ ⊢[PRAAx] qadd (qmul (radiusPoint one h) (radiusPoint G F)) (radiusPoint c F) ≐
      radiusPoint (G+c*h) (F*h) :=
    (qadd_congr first second).eqTrans (radius_add_same G (c*h) (F*h) hFh)
  have outer : Γ ⊢[PRAAx] qmul (radiusPoint one b) (radiusPoint (G+c*h) (F*h)) ≐ radiusPoint (G+h*c) (b*h*F) :=
    (radius_multiply one b (G+c*h) (F*h) hb hFh).eqTrans (radius_congr (by ipra_ring) (by ipra_ring))
  exact outer.eqSymm.eqTrans (qmul_congr (.eqRefl _) inner.eqSymm)

private theorem pull_left (x y c : PTm n) : Γ ⊢[PRAAx] qmul x (qmul y c) ≐ qmul y (qmul x c) :=
  (qmul_associative x y c).eqSymm.eqTrans
    ((qmul_congr (qmul_commutative x y) (.eqRefl _)).eqTrans (qmul_associative y x c))

theorem distribute (μ ι r ℓ y : PTm n) :
    Γ ⊢[PRAAx] qmul μ (qmul ι (qadd (qmul r ℓ) y)) ≐
      qadd (qmul r (qmul (qmul ι μ) ℓ)) (qmul y (qmul ι μ)) := by
  have first : Γ ⊢[PRAAx] qmul μ (qmul ι (qadd (qmul r ℓ) y)) ≐ qmul (qmul ι μ) (qadd (qmul r ℓ) y) :=
    (qmul_associative μ ι _).eqSymm.eqTrans (qmul_congr (qmul_commutative μ ι) (.eqRefl _))
  exact first.eqTrans ((GaussianRationalCoefficientScaling.qmul_add _ _ _).eqTrans
    (qadd_congr (pull_left _ _ _) (qmul_commutative _ _)))

/-- **One node, exactly**: `μ_i·logShare_i = (1/h)·panel_i·ℓ_i + (c₊/F)·panel_i`. -/
theorem node_split (g : Grid) (p z B : PTm 1) (i x : PTm n)
    (hq : Γ ⊢[PRAAx] le one (scalarAt g.source.modulus x)) :
    Γ ⊢[PRAAx] qmul (mellinPower g p z B i x) (logShare g i x) ≐
      qadd (logPart g p z B i x) (centrePart g p z B i x) := by
  have split := share_split (nodeDen g x) (tot g x) (horizonFact g x)
    (fractionalLog (nodeNum g i x) (nodeDen g x) (meshScale g x) (horizonFact g x)) (scalarAt g.centerPos x)
    (unit_positive _) (totient_positive _ hq) (GammaEulerMesh.factorial_positive _)
  exact (qmul_congr (.eqRefl _) split).eqTrans (distribute _ _ _ _ _)

/-- The window's log sum is the sum of its log part and its centre part. -/
theorem log_sum_split (g : Grid) (p z B : PTm 1) (N x : PTm n)
    (hq : Γ ⊢[PRAAx] le one (scalarAt g.source.modulus x)) :
    Γ ⊢[PRAAx] GaussianRationalFiniteSum.sum (logTerm g p z B) N x ≐
      qadd (GaussianRationalFiniteSum.sum (logPartBody g p z B) N x)
        (GaussianRationalFiniteSum.sum (centrePartBody g p z B) N x) := by
  have rows : Γ ⊢[PRAAx] GaussianRationalFiniteSum.termsEqual (logTerm g p z B)
      (GaussianRationalFiniteSum.addBody (logPartBody g p z B) (centrePartBody g p z B)) N x x := by
    unfold GaussianRationalFiniteSum.termsEqual
    refine .allI (.impI ?_)
    have hq' : Γ.map Fm.shift ⊢[PRAAx] le one (scalarAt g.source.modulus (Syn.shift x)) := by
      simpa [Fm.shift,Syn.shift,subst_scalarAt] using hq.shift
    rw [log_term_at,GaussianRationalFiniteSum.inst2_addBody,log_part_at,centre_part_at]
    exact node_split g p z B (var 0) (Syn.shift x) hq'.wk
  exact (GaussianRationalFiniteSum.sum_congr_bounded _ _ N x x rows).eqTrans
    (GaussianRationalFiniteSum.sum_add _ _ N x)

/-! ### The centre part -/

theorem centre_term (g : Grid) (p z B : PTm 1) (i x : PTm n) :
    Γ ⊢[PRAAx] inst2 (centrePartBody g p z B) i x ≐
      inst2 (GaussianRationalFiniteSum.multiplyBody panelBody) i (centreDatum g p z B x) := by
  rw [centre_part_at]
  have read := (GaussianRationalFiniteSum.multiply_body_at (Γ := Γ) panelBody
    (radiusPoint (scalarAt g.centerPos x) (horizonFact g x)) i
    (PrimeRemainderMellinPowerSum.data (scalarAt p x) (panelZ z B x) (scalarAt B x) (start g x) (nodeDen g x))).eqTrans
    (qmul_congr (.eqRefl _) (PrimeRemainderMellinPowerSum.panel_body_at (scalarAt p x) (panelZ z B x) (scalarAt B x)
      (start g x) (nodeDen g x) i))
  have node : Γ ⊢[PRAAx] panel (scalarAt p x) (panelZ z B x) (scalarAt B x) (start g x+i) (nodeDen g x) ≐
      panel (scalarAt p x) (panelZ z B x) (scalarAt B x) (nodeNum g i x) (nodeDen g x) := by
    ipra_congr (panel (var 0) (var 1) (var 2) (var 3) (var 4) : PTm 5) with
      [.eqRefl _,.eqRefl _,.eqRefl _,start_node g i x,.eqRefl _]
      using [panel,point,GaussianDominantPairAlgebra.radiusPoint]
  exact (read.eqTrans (qmul_congr (.eqRefl _) node)).eqSymm

theorem centre_sum (g : Grid) (p z B : PTm 1) (N x : PTm n) :
    Γ ⊢[PRAAx] GaussianRationalFiniteSum.sum (centrePartBody g p z B) N x ≐
      qmul (radiusPoint (scalarAt g.centerPos x) (horizonFact g x))
        (quadrature (scalarAt p x) (panelZ z B x) (scalarAt B x) (start g x) (nodeDen g x) N) := by
  have rows : Γ ⊢[PRAAx] GaussianRationalFiniteSum.termsEqual (centrePartBody g p z B)
      (GaussianRationalFiniteSum.multiplyBody panelBody) N x (centreDatum g p z B x) := by
    unfold GaussianRationalFiniteSum.termsEqual
    refine .allI (.impI ?_)
    have node := centre_term (Γ := lt (var 0) (Syn.shift N) :: Γ.map Fm.shift) g p z B (var 0) (Syn.shift x)
    simpa only [Syn.shift,subst_centreDatum] using node
  exact (GaussianRationalFiniteSum.sum_congr_bounded _ _ N x _ rows).eqTrans
    (GaussianRationalFiniteSum.sum_multiply panelBody _ N _)

/-! ### The log part -/

theorem inverse_tot_bound (g : Grid) (x : PTm n) (hq : Γ ⊢[PRAAx] le one (scalarAt g.source.modulus x)) :
    Γ ⊢[PRAAx] bounded (radiusPoint one (tot g x)) one one :=
  GaussianCoefficientNameBounds.bounded_radius_mono_den (le_refl _) (totient_positive _ hq)
    (radius_bounded one _ (totient_positive _ hq))

/-- **One node of the log part**: the harmonic log against the named log. -/
theorem log_node (g : Grid) (p z B : PTm 1) (i x K : PTm n)
    (hq : Γ ⊢[PRAAx] le one (scalarAt g.source.modulus x)) (hG : Γ ⊢[PRAAx] logGuardAt g z B i x K) :
    Γ ⊢[PRAAx] distanceBounded (inst2 (logPartBody g p z B) i x)
      (inst2 (GaussianRationalFiniteSum.multiplyBody namedBody) i (logPartDatum g p z B x))
      (logBudget K) (logScale g x) := by
  rw [log_part_at]
  let a := nodeNum g i x
  let b := nodeDen g x
  let v := scalarAt g.gridClock x
  let t := logClockOf g x
  let μd := mellinData (scalarAt z x) (scalarAt B x) a b
  have hb : Γ ⊢[PRAAx] le one b := unit_positive v
  have hab : Γ ⊢[PRAAx] le (unit v) a := le_add_right _ _
  have hs : Γ ⊢[PRAAx] GaussianPositiveRationalLogarithm.source a b := .andI (le_trans hb hab) hb
  have hμ : Γ ⊢[PRAAx] GaussianEuclideanDistanceName.pointCN powerF μd :=
    ClosedFormsPowerNames.power_regular _ a b hs
  have hμK : Γ ⊢[PRAAx] bounded (mellinPower g p z B i x) K one :=
    GaussianCoefficientNameBounds.bounded_radius_mono _ _ _ _ _ (le_refl one) (le_refl one)
      (mul_le_mul_right one hG.andE₁) (GaussianNameBounds.sample_bound powerF μd (scalarAt p x) hμ)
  have hpanel : Γ ⊢[PRAAx] bounded (nodePanel g p z B i x) (one*K) (b*one) :=
    GaussianRationalReciprocal.bounded_product _ _ _ _ _ _ hb (le_refl one) (radius_bounded one b hb) hμK
  have hlog := log_against_name a v (scalarAt g.logClock x) (scalarAt g.source.horizon x) hab hG.andE₂
  have d2 := distance_mul_left (positive_product _ _ hb (le_refl one)) (unit_positive t) hpanel hlog
  have d3 := distance_mul_left_one (positive_product _ _ (positive_product _ _ hb (le_refl one)) (unit_positive t))
    (inverse_tot_bound g x hq) d2
  have target : Γ ⊢[PRAAx] inst2 (GaussianRationalFiniteSum.multiplyBody namedBody) i (logPartDatum g p z B x) ≐
      qmul (radiusPoint one (tot g x)) (qmul (nodePanel g p z B i x)
        (GaussianPositiveRationalLogarithm.sample t a b)) := by
    have read := (GaussianRationalFiniteSum.multiply_body_at (Γ := Γ) namedBody (radiusPoint one (tot g x)) i
      (logDatum (scalarAt p x) (panelZ z B x) (scalarAt B x) t (start g x) b)).eqTrans
      (qmul_congr (.eqRefl _) (named_at (scalarAt p x) (panelZ z B x) (scalarAt B x) t (start g x) b i))
    have pnl : Γ ⊢[PRAAx] panel (scalarAt p x) (panelZ z B x) (scalarAt B x) (start g x+i) b ≐
        nodePanel g p z B i x := by
      ipra_congr (panel (var 0) (var 1) (var 2) (var 3) (var 4) : PTm 5) with
        [.eqRefl _,.eqRefl _,.eqRefl _,start_node g i x,.eqRefl _]
        using [panel,point,GaussianDominantPairAlgebra.radiusPoint,nodePanel,mellinPower,panelZ]
    exact read.eqTrans (qmul_congr (.eqRefl _) (qmul_congr pnl
      (GaussianPositiveRationalLogarithm.sample_congr t b (start_node g i x))))
  exact distance_congr (.eqRefl _) target.eqSymm (.eqRefl _) (.eqRefl _) d3

theorem log_rows (g : Grid) (p z B : PTm 1) (N x K : PTm n)
    (hq : Γ ⊢[PRAAx] le one (scalarAt g.source.modulus x)) (guards : Γ ⊢[PRAAx] logGuards g z B N x K) :
    Γ ⊢[PRAAx] GaussianRationalRiemannRefinement.termsDistance (logPartBody g p z B)
      (GaussianRationalFiniteSum.multiplyBody namedBody) N x (logPartDatum g p z B x) (logBudget K) (logScale g x) := by
  unfold GaussianRationalRiemannRefinement.termsDistance
  refine .allI (.impI ?_)
  have hq' : Γ.map Fm.shift ⊢[PRAAx] le one (scalarAt g.source.modulus (Syn.shift x)) := by
    simpa [Fm.shift,Syn.shift,subst_scalarAt] using hq.shift
  have node := log_node g p z B (var 0) (Syn.shift x) (Syn.shift K) hq'.wk (guards.allOpen.wk.impE Prf.hyp0)
  simpa only [Syn.shift,subst_logPartDatum,subst_logBudget,subst_logScale] using node

/-- Distances of two summands with different denominators add over the product denominator. -/
theorem add_distance (a b u v A B C D : PTm n) (hB : Γ ⊢[PRAAx] le one B) (hD : Γ ⊢[PRAAx] le one D)
    (h1 : Γ ⊢[PRAAx] distanceBounded a u A B) (h2 : Γ ⊢[PRAAx] distanceBounded b v C D) :
    Γ ⊢[PRAAx] distanceBounded (qadd a b) (qadd u v) (A*D+C*B) (B*D) := by
  have hBD := positive_product _ _ hB hD
  have h1' := distance_radius_mono _ _ _ _ (A*D) (B*D) hB hBD
    (le_congr (by ipra_ring) (.eqRefl _) (le_refl ((A*D)*B))) h1
  have h2' := distance_radius_mono _ _ _ _ (C*B) (B*D) hD hBD
    (le_congr (by ipra_ring) (.eqRefl _) (le_refl ((C*B)*D))) h2
  exact GaussianNameArithmetic.sum_distance _ _ _ _ _ _ _ hBD h1' h2'

/-- **The window's log sum against its closed form, from the power-times-log quadrature.** -/
theorem log_window (g : Grid) (p z B : PTm 1) (R T K N x EL DL : PTm n)
    (hq : Γ ⊢[PRAAx] le one (scalarAt g.source.modulus x))
    (guards : Γ ⊢[PRAAx] logGuards g z B N x K)
    (quad : Γ ⊢[PRAAx] logQuadrature (scalarAt p x) (panelZ z B x) (scalarAt B x) (logClockOf g x)
      (start g x) (nodeDen g x) N EL DL)
    (hDL : Γ ⊢[PRAAx] le one DL)
    (sep : Γ ⊢[PRAAx] separated (panelZ z B x) (scalarAt B x))
    (hc : Γ ⊢[PRAAx] GaussianEulerExponentCompactBounds.source (shifted (panelZ z B x) (scalarAt B x)) R (scalarAt B x) one)
    (ht : Γ ⊢[PRAAx] le (start g x+N) (T*nodeDen g x))
    (small : Γ ⊢[PRAAx] le (R+one) (start g x))
    (clock : Γ ⊢[PRAAx] le (scalarAt g.gridClock x+scalarAt g.gridClock x) (scalarAt p x)) :
    Γ ⊢[PRAAx] distanceBounded (GaussianRationalFiniteSum.sum (logTerm g p z B) N x)
      (qadd (qmul (radiusPoint one (tot g x))
          (logPrimitiveDiff (scalarAt p x) (panelZ z B x) (scalarAt B x) (logClockOf g x) (start g x) (nodeDen g x) N))
        (qmul (radiusPoint (scalarAt g.centerPos x) (horizonFact g x))
          (primitiveDiff (scalarAt p x) (panelZ z B x) (scalarAt B x) (start g x) (nodeDen g x) N)))
      ((N*logBudget K*DL+one*EL*logScale g x)*(horizonFact g x*nodeDen g x)+
        scalarAt g.centerPos x*cost R (scalarAt B x) T*(logScale g x*DL))
      ((logScale g x*DL)*(horizonFact g x*nodeDen g x)) := by
  let v := scalarAt g.gridClock x
  let b := nodeDen g x
  let a := start g x
  let F := horizonFact g x
  have hb : Γ ⊢[PRAAx] le one b := unit_positive v
  have hF : Γ ⊢[PRAAx] le one F := GammaEulerMesh.factorial_positive _
  have hS : Γ ⊢[PRAAx] le one (logScale g x) :=
    positive_product _ _ (positive_product _ _ hb (le_refl one)) (unit_positive _)
  -- the log part
  have summed := GaussianRationalRiemannRefinement.sum_distance _ _ N x _ _ _ hS (log_rows g p z B N x K hq guards)
  have pulled := distance_congr (.eqRefl _) (GaussianRationalFiniteSum.sum_multiply namedBody _ N _)
    (.eqRefl _) (.eqRefl _) summed
  have scaledQuad := distance_mul_left_one hDL (inverse_tot_bound g x hq) quad
  have logPartBound := GaussianReconstructionRoots.distance_triangle _ _ _ _ _ _ _ hS hDL pulled scaledQuad
  -- the centre part
  have mellin := distance_symmetric _ _ _ _ hb
    (dyadic_mellin_power (scalarAt p x) (panelZ z B x) R (scalarAt B x) T a v N sep hc (le_add_right _ _) ht small clock)
  have centreScaled := distance_mul_left hF hb (radius_bounded (scalarAt g.centerPos x) F hF) mellin
  have centreBound := distance_congr (centre_sum g p z B N x).eqSymm (.eqRefl _) (.eqRefl _) (.eqRefl _) centreScaled
  have total := add_distance _ _ _ _ _ _ _ _ (positive_product _ _ hS hDL) (positive_product _ _ hF hb)
    logPartBound centreBound
  exact distance_congr (log_sum_split g p z B N x hq).eqSymm (.eqRefl _) (.eqRefl _) (.eqRefl _) total

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.ClosedFormsLogSum
