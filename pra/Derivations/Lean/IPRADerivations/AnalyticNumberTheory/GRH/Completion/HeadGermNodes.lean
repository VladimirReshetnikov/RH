import IPRADerivations.AnalyticNumberTheory.GRH.Completion.HeadGermAgreement
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.NodeJoinMass

/-!
# The head of the window of the continuation: nodes, densities, weights, arguments

Notation of `NodeJoinGrid`, `NodeJoinMass`: the base grid `g` (dyadic clock `v`, `b = 2^v`), the
configuration `s₀`, `L = blockFloor g s₀` the cutoff floor of the cofinal near bound,
`G = nodeGrid g s₀ c T P` the grid of the continuation (offset `b·L`: nodes `n = b(L+1) + i`, points
`y = n/b ≥ L + 1`), `r = nodeExp g s₀` the anchor exponent (`2^r ≤ L+1 ≤ 2·2^r`), the window weights
`w̃_i = 2^(−ν)·ρ_i·(1/n_i)·κ'_i` (`nodeJoinWeight`), `κ'_i = sample(q, n_i, 2^r b, J_t, W)`, and the
arguments `a_i = (u/v')·logPoint(n_i, 2^r b, ·)` (`nodeJoinArgument`). The stage `t` enters through
the stage datum `(t,x)` only in the kernel exponent `J_t/W`, `J_t = j_k·2v' ∸ t·u·w`, `W = w·2v'`
(`ActualScheduleFamily.stageGrid`): `σ_t = j_k/w − t·u/(2v')`; the density, the Jacobian `1/n_i`,
the nodes and the arguments do not move. The window polynomial of the stage `t` is a germ of
`2^(−ν)·2^(rs)·Σ_{window} ρ_n·(1/n)·(n/b)^(−s)` in the chart `s = σ_t − (u/v')·ζ`.

## The window formulas do not extend to the missing nodes

The head is the same sum over the nodes `b ≤ n < b(L+1)` (`1 ≤ y < L+1`) with the signed density.
The formulas of the window cannot be evaluated there as they stand:

1. the density `PrimeRemainderPositiveLaplaceDensity.densityPoint` is
   `a·(Q·Bar + D·N ∸ D·P)/(b·D·Q)`: the difference is the TRUNCATED subtraction `gap`, so where the
   barrier does not dominate the remainder the formula gives `0`, not the negative value;
2. the nodes of the anchored kernel grid are `2^r b + (b(L+1) ∸ 2^r b) + i`
   (`AnchoredChainGrid.anchorGrid`): no index reaches a node below the first node of the window;
3. the argument `logPoint(n, 2^r b, ·)` is a nonnegative fraction by construction and is the
   harmonic logarithm only for `n ≥ 2^r b` (`PrimeRemainderDyadicLaplaceLogNode.common_log_readback`);
   the kernel `sample(q, n, 2^r b, J, W)` is not affected (its name is regular for all positive
   `n`).
Moreover the change of centre of a quadrature (`HeadGermHalf`) uses nonnegative weights AND
nonnegative arguments.

## The definitions

* `headGrid g s₀ c T P`: the grid of the continuation with the offset `0`: nodes `n = b + i`.
  `headCount g s₀ = b·L` (the offset of the grid of the continuation, `head_count_at`): the head is
  the node range `i < b·L`, and the node `b·L + i` of the head grid is the node `i` of the window
  (`head_node_shift`). All clocks, the source, the kernel exponent and the shift are those of the
  grid of the continuation.
* `barrierDensity`, `remainderDensity`: the two parts `ρ⁺ = a·(Q·Bar + D·N)/(b·D·Q)` and
  `ρ⁻ = a·D·P/(b·D·Q)` of the node-source density (same source, centres, clocks as
  `NodeSourceDensity.nodeDensity`); the signed density is `ρ⁺ − ρ⁻`, and `nodeDensity` is its
  truncation at zero. Both are nonnegative reals at every node, from `srcF` and the clock floor alone
  (`barrier_density_positive`, `remainder_density_positive`, `barrier_positive_terms`,
  `remainder_positive_terms`): no near bound is needed.
* `headPosWeight`, `headNegWeight`: `rhoWeight ρ± (headGrid) 0`: the weight formula of the window
  (`NodeJoinWeight.rhoWeight`) on the head grid with the anchor exponent `0`:
  `ρ±_n·(1/n)·sample(q, n, b, J_t, W)`, kernels measured from `b`; `headArgument`:
  `(u/v')·logPoint(n, b, ·) ≥ 0`. `head_positive`: the weights and the arguments are nonnegative
  reals on every node range at every stage datum.
* `contHeadPos`, `contHeadNeg`: the two halves `HeadGermStage.headHalf` of the head;
  `contHeadedProgram g s₀ c T P G H = productProgram (headedFactor G Hp Hm) H`.
* `cont_head_sides`: the stage inputs `HeadGermStage.halfSide` of the two halves with the positivity
  discharged; the caps, the truncation guards and the kernel recentrings remain.

So the head at the stage `t` is `Hd_t(ζ) = Σ_{b ≤ n < b(L+1)} (ρ⁺_n − ρ⁻_n)·(1/n)·κ_n(σ_t)·E(ζ·a_n)`,
a germ of `Hd(s) = Σ (ρ⁺_n − ρ⁻_n)·(1/n)·(n/b)^(−s)` in the chart `s = σ_t − (u/v')·ζ` of the
stage: the same chart as the window and as the charts of the pole sum. It carries no anchor and no
normalisation: the factor `2^(−ν)·2^(rs)` of the window is the second factor `H` of the model
program (`PoleSumAnchor.anchorFamily`), which multiplies `Ψ − Hd`.

Not proved here: the caps of the two halves (`HeadGermHalf.half_cap` reduces them to node bounds:
`|ρ⁺_n| ≤ n(2 + ⌈log₂(n/b)⌉ + C)/b` is the proof of `NodeJoinCap.uniform_node_density_cap`; no bound
of `ρ⁻_n`, i.e. of `fractionalPos`, is in the tree; the arguments are at most `u·(r+1)` by
`DecayCapDisk.argument_cap`), the kernel recentring of the halves between consecutive stages
(`HeadGermStage.halfSide`), the identity `nodeDensity = ρ⁺ − ρ⁻` where the gap is not truncated, and
the equality of the densities of the head grid at `b·L + i` and of the window at `i` (same formula
at equal nodes; only the nodes are compared here).
-/

set_option autoImplicit false
set_option maxHeartbeats 3200000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.HeadGermNodes

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.AnalyticNumberTheory.Totient (phi)
open CenteredGeometricPrimeModelGuard (totient_positive)
open GaussianCoefficientNameBounds (unit unit_positive)
open GaussianDominantPairAlgebra (radiusPoint)
open GaussianPositiveExponentialTermBound (actual_positive_fraction)
open GaussianPositiveRealArithmetic (positive positiveTerms)
open PrimeRemainderDyadicLaplaceQuadrature (Grid nodeNum nodeDen integerCutoff argumentBody)
open PrimeRemainderPositiveLaplaceBarrier (barrier)
open PrimeRemainderDyadicCutoffBound (meshFactor)
open PrimeRemainderFractionalCenteredBound (fractionalPos fractionalNeg fractionalDen)
open PrimeRemainderPairedSourceConfiguration (Inputs)
open PrimeRemainderCenterName (source)
open SignedGammaWindowSelection.Grid (scalarAt subst_scalarAt)
open NearRowsCofinal (movingSource movingNeg movingPos)
open NearRowsBlockGrid (blockOrder lift liftInputs)
open BlockNodesLift (subst_source)
open BlockNodesGuard (blockFloor)
open NodeSourceDensity (nodeInput nodeLog nodeReady)
open NodeSourceWindow (fixedGrid fixed_anchor_at fixed_offset_at node_ready_at)
open AnchoredChainGrid (anchoredStage)
open NodeJoinWeight (rhoWeight rho_positive)
open NodeJoinGrid (nodeGrid)
open ModelJoinProduct (productProgram)
open ActualScheduleClock (demand degreeProgram)
open FinitePolePilotChain (diskCap)
open PrimeRemainderLaplaceCoefficientBuffer (buffer)
open WideCapOverlap (truncationGuard)
open ChartRecentringHead (kernelRecentring)
open HeadGermStage (headHalf headedFactor halfSide)

variable {n : ℕ} {Γ : List (Fm PTm n)}

/-! ### The two parts of the node-source density -/

/-- **The barrier part** `ρ⁺ = a·(Q·Bar + D·N)/(b·D·Q)` of the node-source density at the node `i`. -/
def barrierDensity (g : Grid) (S : Inputs) (t : PTm 1) (i x : PTm n) : PTm n :=
  let a := nodeNum g i x
  let b := nodeDen g x
  let X := nodeInput g i x
  let j := scalarAt g.nearOrder x
  let m := meshFactor (scalarAt (nodeLog S t) X) (scalarAt g.gridClock x)
  let N := fractionalNeg (movingSource S t) a b m X (scalarAt (movingPos S t) X)
  let Q := fractionalDen (movingSource S t) a X
  let D := unit (scalarAt g.barrierClock x)
  radiusPoint (a*(Q*barrier a b j (succ (j+succ j)) D+D*N)) (b*D*Q)

/-- **The remainder part** `ρ⁻ = a·D·P/(b·D·Q)` of the node-source density at the node `i`. -/
def remainderDensity (g : Grid) (S : Inputs) (t : PTm 1) (i x : PTm n) : PTm n :=
  let a := nodeNum g i x
  let b := nodeDen g x
  let X := nodeInput g i x
  let P := fractionalPos (movingSource S t) a b (integerCutoff g i x) X (scalarAt (movingNeg S t) X)
  let Q := fractionalDen (movingSource S t) a X
  let D := unit (scalarAt g.barrierClock x)
  radiusPoint (a*(D*P)) (b*D*Q)

/-- The common denominator `b·D·Q` of the two parts is positive at a ready node. -/
theorem density_den_positive (g : Grid) (S : Inputs) (t : PTm 1) (i x : PTm n)
    (ready : Γ ⊢[PRAAx] nodeReady g S t i x) :
    Γ ⊢[PRAAx] le one (nodeDen g x*unit (scalarAt g.barrierClock x)*
      fractionalDen (movingSource S t) (nodeNum g i x) (nodeInput g i x)) := by
  have hb : Γ ⊢[PRAAx] le one (nodeDen g x) := unit_positive _
  have ha : Γ ⊢[PRAAx] le one (nodeNum g i x) := le_trans hb (le_add_right _ _)
  have hD : Γ ⊢[PRAAx] le one (unit (scalarAt g.barrierClock x)) := unit_positive _
  have hh : Γ ⊢[PRAAx] le one (phi (scalarAt (movingSource S t).modulus (nodeInput g i x))) :=
    totient_positive _ ready.andE₂.andE₁
  dsimp only [fractionalDen]
  ipra_pos [hb, hD, hh, ha]

/-- **The barrier part is a nonnegative real** at a ready node. -/
theorem barrier_density_positive (g : Grid) (S : Inputs) (t : PTm 1) (i x : PTm n)
    (ready : Γ ⊢[PRAAx] nodeReady g S t i x) : Γ ⊢[PRAAx] positive (barrierDensity g S t i x) :=
  actual_positive_fraction _ _ (density_den_positive g S t i x ready)

/-- **The remainder part is a nonnegative real** at a ready node. -/
theorem remainder_density_positive (g : Grid) (S : Inputs) (t : PTm 1) (i x : PTm n)
    (ready : Γ ⊢[PRAAx] nodeReady g S t i x) : Γ ⊢[PRAAx] positive (remainderDensity g S t i x) :=
  actual_positive_fraction _ _ (density_den_positive g S t i x ready)

/-- The barrier part as a program of `(node, datum)`. -/
def barrierBody (g : Grid) (s₀ : Inputs) : PTm 2 :=
  barrierDensity g (liftInputs s₀) (lift (blockOrder g)) (var 0) (var 1)

/-- The remainder part as a program of `(node, datum)`. -/
def remainderBody (g : Grid) (s₀ : Inputs) : PTm 2 :=
  remainderDensity g (liftInputs s₀) (lift (blockOrder g)) (var 0) (var 1)

theorem barrier_body_at (g : Grid) (s₀ : Inputs) (i x : PTm n) :
    inst2 (barrierBody g s₀) i x = barrierDensity g (liftInputs s₀) (lift (blockOrder g)) i x := by
  simp [inst2,barrierBody,barrierDensity,nodeInput,nodeDen,nodeNum,integerCutoff,
    subst_scalarAt,subst_pairT,
    PrimeRemainderFractionalCenteredBound.fractionalNeg,
    PrimeRemainderFractionalCenteredBound.fractionalDen,
    PrimeRemainderFractionalHarmonicLog.fractionalLog,
    PrimeRemainderDyadicCutoffBound.meshFactor,PrimeRemainderDyadicCutoffBound.rightCutoff]

theorem remainder_body_at (g : Grid) (s₀ : Inputs) (i x : PTm n) :
    inst2 (remainderBody g s₀) i x = remainderDensity g (liftInputs s₀) (lift (blockOrder g)) i x := by
  simp [inst2,remainderBody,remainderDensity,nodeInput,nodeDen,nodeNum,integerCutoff,
    subst_scalarAt,subst_pairT,
    PrimeRemainderFractionalCenteredBound.fractionalPos,
    PrimeRemainderFractionalCenteredBound.fractionalDen,
    PrimeRemainderRationalCutoffMonotonicity.numerator,
    PrimeRemainderDyadicCutoffBound.rightCutoff]

/-- **The barrier part is nonnegative on every node range**, from `srcF` and the clock floor. -/
theorem barrier_positive_terms (g : Grid) (s₀ : Inputs) (N x : PTm n)
    (srcF : Γ ⊢[PRAAx] source (scalarAt s₀.leftModulus x) (scalarAt s₀.twist x))
    (clock : Γ ⊢[PRAAx] le (scalarAt g.gridClock x) (scalarAt s₀.logMin x)) :
    Γ ⊢[PRAAx] positiveTerms (barrierBody g s₀) N x := by
  unfold positiveTerms
  ipra_enter [_hi] with [srcF, clock] using [subst_source, subst_scalarAt]
  rw [barrier_body_at]
  exact barrier_density_positive g _ _ (var 0) _ (node_ready_at g s₀ (var 0) _ clock srcF.andE₁)

/-- **The remainder part is nonnegative on every node range**, from `srcF` and the clock floor. -/
theorem remainder_positive_terms (g : Grid) (s₀ : Inputs) (N x : PTm n)
    (srcF : Γ ⊢[PRAAx] source (scalarAt s₀.leftModulus x) (scalarAt s₀.twist x))
    (clock : Γ ⊢[PRAAx] le (scalarAt g.gridClock x) (scalarAt s₀.logMin x)) :
    Γ ⊢[PRAAx] positiveTerms (remainderBody g s₀) N x := by
  unfold positiveTerms
  ipra_enter [_hi] with [srcF, clock] using [subst_source, subst_scalarAt]
  rw [remainder_body_at]
  exact remainder_density_positive g _ _ (var 0) _ (node_ready_at g s₀ (var 0) _ clock srcF.andE₁)

/-! ### The head grid -/

/-- **The head grid**: the grid of the continuation with the offset `0`; its nodes are `b + i`. -/
def headGrid (g : Grid) (s₀ : Inputs) (c T P : PTm 1) : Grid :=
  { nodeGrid g s₀ c T P with offset := zero }

/-- **The node count of the head**: `b·L`, the offset of the grid of the continuation. -/
def headCount (g : Grid) (s₀ : Inputs) : PTm 1 := (fixedGrid g s₀).offset

/-- `headCount = b·L`. -/
theorem head_count_at (g : Grid) (s₀ : Inputs) (x : PTm n) :
    Γ ⊢[PRAAx] scalarAt (headCount g s₀) x ≐
      pw two (scalarAt g.gridClock x)*scalarAt (blockFloor g s₀) x := by
  show Γ ⊢[PRAAx] scalarAt (fixedGrid g s₀).offset x ≐ _
  rw [fixed_offset_at, fixed_anchor_at]
  exact congrMul (.eqRefl _)
    ((congrMonus (by ipra_ring : Γ ⊢[PRAAx] succ (succ (scalarAt (blockFloor g s₀) x)) ≐
      scalarAt (blockFloor g s₀) x+two) (.eqRefl two)).eqTrans (add_monus _ _))

/-- **The window continues the head**: the node `b·L + i` of the head grid is the node `i` of the
grid of the continuation. -/
theorem head_node_shift (g : Grid) (s₀ : Inputs) (c T P : PTm 1) (i x : PTm n) :
    Γ ⊢[PRAAx] nodeNum (headGrid g s₀ c T P) (scalarAt (headCount g s₀) x+i) x ≐
      nodeNum (nodeGrid g s₀ c T P) i x := by
  show Γ ⊢[PRAAx] nodeDen (nodeGrid g s₀ c T P) x+
      (scalarAt (zero : PTm 1) x+(scalarAt (fixedGrid g s₀).offset x+i)) ≐
    nodeDen (nodeGrid g s₀ c T P) x+(scalarAt (fixedGrid g s₀).offset x+i)
  rw [show scalarAt (zero : PTm 1) x = (zero : PTm n) from by simp [scalarAt]]
  ipra_ring

/-! ### The weights and the arguments of the head -/

/-- The weights of the positive half of the head: `ρ⁺_n·(1/n)·sample(q, n, b, J_t, W)`. -/
abbrev headPosWeight (g : Grid) (s₀ : Inputs) (c T P : PTm 1) : PTm 2 :=
  rhoWeight (barrierBody (headGrid g s₀ c T P) s₀) (headGrid g s₀ c T P) zero

/-- The weights of the negative half of the head: `ρ⁻_n·(1/n)·sample(q, n, b, J_t, W)`. -/
abbrev headNegWeight (g : Grid) (s₀ : Inputs) (c T P : PTm 1) : PTm 2 :=
  rhoWeight (remainderBody (headGrid g s₀ c T P) s₀) (headGrid g s₀ c T P) zero

/-- The arguments of the head: `(u/v')·logPoint(n, b, ·)`. -/
abbrev headArgument (g : Grid) (s₀ : Inputs) (c T P : PTm 1) : PTm 2 :=
  argumentBody (anchoredStage (headGrid g s₀ c T P) zero)

/-- **The weights of the two halves and the arguments of the head are nonnegative reals** on every
node range `N` at every stage datum `(t,x)`, from `srcF`, the clock floor and `1 ≤ v'`. -/
theorem head_positive (g : Grid) (s₀ : Inputs) (c T P : PTm 1) (N t x : PTm n)
    (srcF : Γ ⊢[PRAAx] source (scalarAt s₀.leftModulus x) (scalarAt s₀.twist x))
    (clock : Γ ⊢[PRAAx] le (scalarAt g.gridClock x) (scalarAt s₀.logMin x))
    (hv : Γ ⊢[PRAAx] le one (scalarAt g.shiftDenominator x)) :
    Γ ⊢[PRAAx] positiveTerms (headPosWeight g s₀ c T P) N (pairT t x) ⋏
      positiveTerms (headNegWeight g s₀ c T P) N (pairT t x) ⋏
      positiveTerms (headArgument g s₀ c T P) N (pairT t x) :=
  have hp := rho_positive (barrierBody (headGrid g s₀ c T P) s₀) (headGrid g s₀ c T P) zero N t x
    (barrier_positive_terms (headGrid g s₀ c T P) s₀ N x srcF clock) hv
  have hm := rho_positive (remainderBody (headGrid g s₀ c T P) s₀) (headGrid g s₀ c T P) zero N t x
    (remainder_positive_terms (headGrid g s₀ c T P) s₀ N x srcF clock) hv
  .andI hp.andE₁ (.andI hm.andE₁ hp.andE₂)

/-! ### The programs of the continuation -/

/-- The positive half of the head as a germ program. -/
abbrev contHeadPos (g : Grid) (s₀ : Inputs) (c T P : PTm 1) : PTm 3 :=
  headHalf (headPosWeight g s₀ c T P) (headArgument g s₀ c T P) (headCount g s₀)

/-- The negative half of the head as a germ program. -/
abbrev contHeadNeg (g : Grid) (s₀ : Inputs) (c T P : PTm 1) : PTm 3 :=
  headHalf (headNegWeight g s₀ c T P) (headArgument g s₀ c T P) (headCount g s₀)

/-- **The headed model program of the continuation**: `(G − Hd)·H`, truncated to the degree of the
continuation, `Hd` the head of the window. -/
abbrev contHeadedProgram (g : Grid) (s₀ : Inputs) (c T P : PTm 1) (G H : PTm 3) : PTm 3 :=
  productProgram (headedFactor G (contHeadPos g s₀ c T P) (contHeadNeg g s₀ c T P)) H

/-- **The inputs `HeadGermStage.halfSide` of the two halves of the head of the continuation at one
stage**, with the positivity discharged: what remains are the caps on `|ζ| ≤ 64` at the two stages,
the truncation guards and the kernel recentrings. -/
theorem cont_head_sides (g : Grid) (s₀ : Inputs) (c T P : PTm 1) (cap : PTm 2) (extra : PTm 3)
    (Ap Am b t k x : PTm n)
    (srcF : Γ ⊢[PRAAx] source (scalarAt s₀.leftModulus x) (scalarAt s₀.twist x))
    (clock : Γ ⊢[PRAAx] le (scalarAt g.gridClock x) (scalarAt s₀.logMin x))
    (hv : Γ ⊢[PRAAx] le one (scalarAt g.shiftDenominator x))
    (capP : Γ ⊢[PRAAx] diskCap
      (buffer (headPosWeight g s₀ c T P) (headArgument g s₀ c T P)
        (inst3 degreeProgram t (ap3 (demand cap extra) t k x) x) (inst1 (headCount g s₀) x) (pairT t x))
      (num 64) one Ap one)
    (capP' : Γ ⊢[PRAAx] diskCap
      (buffer (headPosWeight g s₀ c T P) (headArgument g s₀ c T P) (inst3 degreeProgram (succ t) k x)
        (inst1 (headCount g s₀) x) (pairT (succ t) x))
      (num 64) one Ap one)
    (guardP : Γ ⊢[PRAAx] truncationGuard (inst3 degreeProgram t (ap3 (demand cap extra) t k x) x)
      (inst3 degreeProgram (succ t) k x) Ap (succ (k+two)+b))
    (kernelP : Γ ⊢[PRAAx] kernelRecentring (headPosWeight g s₀ c T P) (headArgument g s₀ c T P)
      (inst1 (headCount g s₀) x) (inst3 degreeProgram t (ap3 (demand cap extra) t k x) x)
      (inst3 degreeProgram (succ t) k x) (pairT t x) (pairT (succ t) x) (succ (k+two)+b))
    (capM : Γ ⊢[PRAAx] diskCap
      (buffer (headNegWeight g s₀ c T P) (headArgument g s₀ c T P)
        (inst3 degreeProgram t (ap3 (demand cap extra) t k x) x) (inst1 (headCount g s₀) x) (pairT t x))
      (num 64) one Am one)
    (capM' : Γ ⊢[PRAAx] diskCap
      (buffer (headNegWeight g s₀ c T P) (headArgument g s₀ c T P) (inst3 degreeProgram (succ t) k x)
        (inst1 (headCount g s₀) x) (pairT (succ t) x))
      (num 64) one Am one)
    (guardM : Γ ⊢[PRAAx] truncationGuard (inst3 degreeProgram t (ap3 (demand cap extra) t k x) x)
      (inst3 degreeProgram (succ t) k x) Am (succ (k+two)+b))
    (kernelM : Γ ⊢[PRAAx] kernelRecentring (headNegWeight g s₀ c T P) (headArgument g s₀ c T P)
      (inst1 (headCount g s₀) x) (inst3 degreeProgram t (ap3 (demand cap extra) t k x) x)
      (inst3 degreeProgram (succ t) k x) (pairT t x) (pairT (succ t) x) (succ (k+two)+b)) :
    Γ ⊢[PRAAx]
      halfSide (headPosWeight g s₀ c T P) (headArgument g s₀ c T P) (headCount g s₀) cap extra Ap b t k x ⋏
      halfSide (headNegWeight g s₀ c T P) (headArgument g s₀ c T P) (headCount g s₀) cap extra Am b t k x := by
  have pos := head_positive g s₀ c T P (inst1 (headCount g s₀) x) t x srcF clock hv
  unfold halfSide
  exact .andI
    (.andI pos.andE₁ (.andI pos.andE₂.andE₂ (.andI capP (.andI capP' (.andI guardP kernelP)))))
    (.andI pos.andE₂.andE₁ (.andI pos.andE₂.andE₂ (.andI capM (.andI capM' (.andI guardM kernelM)))))

/-- `HeadGermAgreement.headed_agreement` at the head of the continuation concludes the agreement with
`contHeadedProgram` (a check of the statement). -/
example (g : Grid) (s₀ : Inputs) (M c T P : PTm 1) (G H : PTm 3) (x Ag Ap Am A Ah b : PTm n) : True := by
  have _chk := fun a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 a15 a16 =>
    (HeadGermAgreement.headed_agreement (Γ := Γ) g s₀ M c T P G (headPosWeight g s₀ c T P)
      (headArgument g s₀ c T P) (headNegWeight g s₀ c T P) (headArgument g s₀ c T P) (headCount g s₀) H
      x Ag Ap Am A Ah b a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 a15 a16 :
      Γ ⊢[PRAAx] FinitePolePilotDisk.innerAgreement _
        (inst3 (contHeadedProgram g s₀ c T P G H) (scalarAt T x) (scalarAt P x) x) _)
  trivial

#print axioms barrier_positive_terms
#print axioms remainder_positive_terms
#print axioms head_count_at
#print axioms head_node_shift
#print axioms head_positive
#print axioms cont_head_sides

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.HeadGermNodes
