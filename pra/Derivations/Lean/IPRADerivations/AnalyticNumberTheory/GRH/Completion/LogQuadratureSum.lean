import IPRADerivations.AnalyticNumberTheory.GRH.Completion.LogQuadratureCell

/-!
# The power-times-log quadrature, and the logarithm closed form of the window

Notation of `ClosedFormsLogSum` and `LogQuadratureCell`: the datum `logDatum p Z B t a b`, the
body `(1/b)·point(p, Z, B, a+i, b)·L_t((a+i)/b)` (`namedBody`), the primitive
`Φ(y) = y^{Z/B}·(L_t(y)/(Z/B) − 1/(Z/B)²)` (`logPrimitive`), and the error of one cell
`cellNumerator p t R B T b / cellDenominator p t b` with `cellDenominator = b²·2^p·2^t`.

## Results (arbitrary terms, arbitrary context)

* `log_quadrature`: under the guards of `LogQuadratureCell.log_primitive_cell` for the nodes
  `a, …, a+N−1` (`separated Z B`; `Z` and `Z + B` in the compact disk of radius `R·B`;
  `1 ≤ b ≤ a`; `a + N ≤ T·b`; `R + 1 ≤ a`) the hypothesis `ClosedFormsLogSum.logQuadrature` holds with
  `E = N·cellNumerator p t R B T b` and `D = cellDenominator p t b`:

      |Σ_{i<N} (1/b)·point(p,Z,B,a+i,b)·L_t((a+i)/b) − (Φ((a+N)/b) − Φ(a/b))| ≤ N·cellNumerator/(b²·2^p·2^t).

  The proof telescopes `log_primitive_cell` with `GaussianRationalParameterTelescope.forward_sum`
  and `GaussianRationalRiemannRefinement.sum_distance`.
* `log_window_closed`: `ClosedFormsLogSum.log_window` with its `logQuadrature` hypothesis
  discharged by `log_quadrature` at the window datum (`p`, `Z = panelZ z B x`, `B`, the log clock
  `logClockOf g x`, `a = start g x`, `b = nodeDen g x`).

The remaining hypotheses of `log_window_closed` are those of `log_window` (the node guards
`logGuards`, which contain the cap `K`; `1 ≤ q`; `separated`; the compact disk of `Z + B`; the
compact endpoint `a + N ≤ T·b`; `R + 1 ≤ a`; the power clock `2v ≤ p`) and one new checkable guard:
the compact disk of `Z` itself (`hz`). No mathematical input is left open. The error
`N·cellNumerator/cellDenominator` is `O(N/b²) = O(T/b)` only when both clocks satisfy `2^p, 2^t ≥ b²`;
this is not assumed here.
-/

set_option autoImplicit false
set_option maxHeartbeats 1600000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.LogQuadratureSum

open_ipra
open LeanProofs.IPRA.Analysis
open GaussianCoefficientNameBounds (unit unit_positive)
open GaussianEulerPowerIncrement (point)
open GaussianGammaEulerHeadShift (shifted)
open GaussianNamedDifferenceQuotient (separated inverse)
open GaussianRationalDistanceOrder (distance_congr distance_symmetric)
open GaussianRationalHorner (qadd qmul positive_product)
open GaussianRationalMetric (qsub distanceBounded)
open GaussianRationalParameterTelescope (forward forward_at forward_sum)
open GaussianRationalRiemannRefinement (termsDistance)
open GaussianRationalSyntheticDivision (qsub_congr)
open GaussianDominantPairAlgebra (radiusPoint)
open PrimeRemainderMellinPowerCell (panel)
open PrimeRemainderDyadicLaplaceQuadrature (Grid nodeDen)
open SignedGammaWindowSelection.Grid (scalarAt)
open ClosedFormsBarrierSum (start)
open ClosedFormsLogSum (logPrimitive logPrimitiveDiff logQuadrature logDatum namedBody named_at subst_logDatum
  logTerm tot horizonFact logClockOf panelZ logGuards logBudget logScale)
open LogQuadratureCell (cellNumerator cellDenominator subst_cellNumerator subst_cellDenominator
  cell_denominator_positive log_primitive_cell)

variable {n : ℕ} {Γ : List (Fm PTm n)}

/-! ### The primitive read at the datum -/

ipra_subst ClosedFormsLogSum.logPrimitive [GaussianEulerPowerIncrement.point]

/-- `Φ((a+i)/b)`, read at `logDatum p Z B t a b`. -/
def primitiveBody : PTm 2 :=
  logPrimitive (fstT (var 1)) (fstT (sndT (var 1))) (fstT (sndT (sndT (var 1))))
    (fstT (sndT (sndT (sndT (var 1))))) (fstT (sndT (sndT (sndT (sndT (var 1)))))+var 0)
    (sndT (sndT (sndT (sndT (sndT (var 1))))))

theorem primitive_at (p Z B t a b i : PTm n) :
    Γ ⊢[PRAAx] inst2 primitiveBody i (logDatum p Z B t a b) ≐ logPrimitive p Z B t (a+i) b := by
  let X := logDatum p Z B t a b
  have t1 := snd_pair (Γ := Γ) p (pairT Z (pairT B (pairT t (pairT a b))))
  have t2 := t1.sndE
  have t3 := t2.sndE
  have t4 := t3.sndE
  ipra_congr (logPrimitive (var 1) (var 2) (var 3) (var 4) (var 5+var 0) (var 6) : PTm 7) with
    [.eqRefl i,(fst_pair _ _ : Γ ⊢[PRAAx] fstT X ≐ p),t1.fstE,t2.fstE,t3.fstE,t4.fstE,t4.sndE]
    using [primitiveBody,logDatum,inst2,logPrimitive,point,GaussianPositiveRationalLogarithm.sample]

theorem primitive_congr (p Z B t b : PTm n) {a c : PTm n} (h : Γ ⊢[PRAAx] a ≐ c) :
    Γ ⊢[PRAAx] logPrimitive p Z B t a b ≐ logPrimitive p Z B t c b := by
  ipra_congr (logPrimitive (var 0) (var 1) (var 2) (var 3) (var 4) (var 5) : PTm 6) with
    [.eqRefl p,.eqRefl Z,.eqRefl B,.eqRefl t,h,.eqRefl b]
    using [logPrimitive,point,GaussianPositiveRationalLogarithm.sample]

/-! ### The rows of the telescope -/

/-- The guards of every cell of the window `a, …, a+N−1`. -/
def cellGuards (Z R B T a b N : PTm n) : Fm PTm n :=
  separated Z B ⋏ (GaussianEulerExponentCompactBounds.source Z R B one ⋏
    (GaussianEulerExponentCompactBounds.source (shifted Z B) R B one ⋏
      (le one b ⋏ (le b a ⋏ (le (a+N) (T*b) ⋏ le (R+one) a)))))

ipra_subst cellGuards

/-- One row: the forward difference of `Φ` at the node `a+i` against the body at `a+i`. -/
theorem row_at (p t Z R B T a b N i : PTm n) (h : Γ ⊢[PRAAx] cellGuards Z R B T a b N)
    (hi : Γ ⊢[PRAAx] lt i N) :
    Γ ⊢[PRAAx] distanceBounded (inst2 (forward primitiveBody) i (logDatum p Z B t a b))
      (inst2 namedBody i (logDatum p Z B t a b)) (cellNumerator p t R B T b) (cellDenominator p t b) := by
  have next : Γ ⊢[PRAAx] a+succ i ≐ a+i+one := by ipra_ring
  have right : Γ ⊢[PRAAx] le (a+i+one) (T*b) :=
    le_trans (le_congr next (.eqRefl _) (add_le_add_left a hi)) h.andE₂.andE₂.andE₂.andE₂.andE₂.andE₁
  have cell := log_primitive_cell p t Z R B T (a+i) b h.andE₁ h.andE₂.andE₁ h.andE₂.andE₂.andE₁
    h.andE₂.andE₂.andE₂.andE₁ (le_trans h.andE₂.andE₂.andE₂.andE₂.andE₁ (le_add_right a i)) right
    (le_trans h.andE₂.andE₂.andE₂.andE₂.andE₂.andE₂ (le_add_right a i))
  rw [forward_at]
  exact distance_congr
    (qsub_congr ((primitive_at p Z B t a b (succ i)).eqTrans (primitive_congr p Z B t b next))
      (primitive_at p Z B t a b i)).eqSymm
    (named_at p Z B t a b i).eqSymm (.eqRefl _) (.eqRefl _) cell

theorem rows (p t Z R B T a b N : PTm n) (h : Γ ⊢[PRAAx] cellGuards Z R B T a b N) :
    Γ ⊢[PRAAx] termsDistance (forward primitiveBody) namedBody N (logDatum p Z B t a b)
      (logDatum p Z B t a b) (cellNumerator p t R B T b) (cellDenominator p t b) := by
  unfold termsDistance
  refine .allI (.impI ?_)
  have h' : Γ.map Fm.shift ⊢[PRAAx] cellGuards (Syn.shift Z) (Syn.shift R) (Syn.shift B) (Syn.shift T)
      (Syn.shift a) (Syn.shift b) (Syn.shift N) := by
    simpa [Fm.shift,Syn.shift] using h.shift
  have node := row_at (Syn.shift p) (Syn.shift t) (Syn.shift Z) (Syn.shift R) (Syn.shift B) (Syn.shift T)
    (Syn.shift a) (Syn.shift b) (Syn.shift N) (var 0) h'.wk Prf.hyp0
  simpa only [Syn.shift,subst_logDatum,subst_cellNumerator,subst_cellDenominator] using node

/-! ### The quadrature -/

/-- **The power-times-log quadrature** (`ClosedFormsLogSum.logQuadrature`), with
`E = N·cellNumerator` and `D = cellDenominator`. -/
theorem log_quadrature (p t Z R B T a b N : PTm n)
    (sep : Γ ⊢[PRAAx] separated Z B)
    (hz : Γ ⊢[PRAAx] GaussianEulerExponentCompactBounds.source Z R B one)
    (hc : Γ ⊢[PRAAx] GaussianEulerExponentCompactBounds.source (shifted Z B) R B one)
    (hb : Γ ⊢[PRAAx] le one b) (hab : Γ ⊢[PRAAx] le b a)
    (ht : Γ ⊢[PRAAx] le (a+N) (T*b)) (small : Γ ⊢[PRAAx] le (R+one) a) :
    Γ ⊢[PRAAx] logQuadrature p Z B t a b N (N*cellNumerator p t R B T b) (cellDenominator p t b) := by
  let X := logDatum p Z B t a b
  have hD := cell_denominator_positive (Γ := Γ) p t b hb
  have raw := GaussianRationalRiemannRefinement.sum_distance (forward primitiveBody) namedBody N X X _ _ hD
    (rows p t Z R B T a b N (.andI sep (.andI hz (.andI hc (.andI hb (.andI hab (.andI ht small)))))))
  have ends : Γ ⊢[PRAAx] GaussianRationalFiniteSum.sum (forward primitiveBody) N X ≐
      logPrimitiveDiff p Z B t a b N :=
    (forward_sum primitiveBody N X).eqTrans
      (qsub_congr (primitive_at p Z B t a b N)
        ((primitive_at p Z B t a b zero).eqTrans (primitive_congr p Z B t b (add_zero a))))
  exact distance_symmetric _ _ _ _ hD (distance_congr ends (.eqRefl _) (.eqRefl _) (.eqRefl _) raw)

/-! ### The logarithm closed form of the window -/

/-- The quadrature numerator `N·cellNumerator` at the window datum. -/
def windowLogError (g : Grid) (p B : PTm 1) (R T N x : PTm n) : PTm n :=
  N*cellNumerator (scalarAt p x) (logClockOf g x) R (scalarAt B x) T (nodeDen g x)

/-- The quadrature denominator `b²·2^p·2^t` at the window datum. -/
def windowLogDen (g : Grid) (p : PTm 1) (x : PTm n) : PTm n :=
  cellDenominator (scalarAt p x) (logClockOf g x) (nodeDen g x)

/-- **The window's log sum against its closed form**: `ClosedFormsLogSum.log_window` with the
power-times-log quadrature discharged by `log_quadrature`. -/
theorem log_window_closed (g : Grid) (p z B : PTm 1) (R T K N x : PTm n)
    (hq : Γ ⊢[PRAAx] le one (scalarAt g.source.modulus x))
    (guards : Γ ⊢[PRAAx] logGuards g z B N x K)
    (sep : Γ ⊢[PRAAx] separated (panelZ z B x) (scalarAt B x))
    (hz : Γ ⊢[PRAAx] GaussianEulerExponentCompactBounds.source (panelZ z B x) R (scalarAt B x) one)
    (hc : Γ ⊢[PRAAx] GaussianEulerExponentCompactBounds.source (shifted (panelZ z B x) (scalarAt B x)) R (scalarAt B x) one)
    (ht : Γ ⊢[PRAAx] le (start g x+N) (T*nodeDen g x))
    (small : Γ ⊢[PRAAx] le (R+one) (start g x))
    (clock : Γ ⊢[PRAAx] le (scalarAt g.gridClock x+scalarAt g.gridClock x) (scalarAt p x)) :
    Γ ⊢[PRAAx] distanceBounded (GaussianRationalFiniteSum.sum (logTerm g p z B) N x)
      (qadd (qmul (radiusPoint one (tot g x))
          (logPrimitiveDiff (scalarAt p x) (panelZ z B x) (scalarAt B x) (logClockOf g x) (start g x) (nodeDen g x) N))
        (qmul (radiusPoint (scalarAt g.centerPos x) (horizonFact g x))
          (PrimeRemainderMellinPowerSum.primitiveDiff (scalarAt p x) (panelZ z B x) (scalarAt B x) (start g x) (nodeDen g x) N)))
      ((N*logBudget K*windowLogDen g p x+one*windowLogError g p B R T N x*logScale g x)*(horizonFact g x*nodeDen g x)+
        scalarAt g.centerPos x*PrimeRemainderMellinPowerSum.cost R (scalarAt B x) T*(logScale g x*windowLogDen g p x))
      ((logScale g x*windowLogDen g p x)*(horizonFact g x*nodeDen g x)) := by
  have hb : Γ ⊢[PRAAx] le one (nodeDen g x) := unit_positive _
  have hab : Γ ⊢[PRAAx] le (nodeDen g x) (start g x) := le_add_right _ _
  have quad := log_quadrature (scalarAt p x) (logClockOf g x) (panelZ z B x) R (scalarAt B x) T (start g x)
    (nodeDen g x) N sep hz hc hb hab ht small
  exact ClosedFormsLogSum.log_window g p z B R T K N x _ _ hq guards quad
    (cell_denominator_positive _ _ _ hb) sep hc ht small clock

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.LogQuadratureSum
