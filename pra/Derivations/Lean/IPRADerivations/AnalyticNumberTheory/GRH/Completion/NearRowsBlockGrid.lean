import IPRADerivations.AnalyticNumberTheory.GRH.Completion.NearRowsBlockScale
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.NearRowsBlockTower
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.NearRowsRetiming

/-!
# The near rows of the Laplace quadrature on one scale block, without retiming

`NearRowsCofinal.near_rows_of_cofinal` derives `nearRows g N x`, the input of
`PrimeRemainderDyadicLaplaceQuadrature.positive_grid`, from the cofinal near bound and the named
hypothesis `retiming g s t N x`. This module removes that hypothesis for a grid built on one scale
block.

## The data

* `g₀ : Grid` supplies the node geometry (offset, dyadic clocks, kernel and shift programs), the
  near order `j = g₀.nearOrder` and the cap `g₀.source.cutoff`; its source mesh, horizon and centres
  are not used.
* `s₀ : Inputs` is a configuration whose programs read the datum `x`.
* `n₀ : PTm 1` is a representative cutoff of the block, a program of the datum.

The exponent of the near bound is `t = j + 1` (`blockOrder g₀`), and
`e = 62501 + 214 t` (`blockExponent g₀ x`) is the exponent of the scale. The block is the set of
cutoffs

  `2 ^ (e J) ≤ k < 2 ^ (e (J + 1))`,   `J = ⌊blog n₀(x) / e⌋`
  (`blockLow g₀ n₀ x ≤ k < blockHigh g₀ n₀ x`, `J = blockIndex g₀ n₀ x`),

on which `chosenNearScale k e = 2 ^ J = chosenNearScale n₀(x) e` (`NearRowsBlockScale`).

* `blockConfig g₀ s₀ n₀ = atNear s₀ n₀ t` is the configuration of the cofinal near bound frozen at
  the representative cutoff, and `blockGrid g₀ s₀ n₀` is `g₀` with the source
  `(originalSource (blockConfig …) s₀.leftModulus).arithmetic` (twist, left modulus, mesh and
  factorial horizon of the frozen configuration; the cutoff field stays the cap of `g₀`) and with
  the centre pair of the same `originalSource`.
* The cofinal near bound is used for the inputs `liftInputs s₀` and the exponent `lift t`, the
  programs of the packed input `z = (k, x)` that read `s₀` and `t` at the second coordinate, and at
  the cutoff coordinate `fstT z`.

## Results (arbitrary terms, arbitrary context)

* `representative_in_block`: a positive representative cutoff `n₀(x)` lies in its block;
* `scale_agree`: on the block, the moving scale at `(k, x)` is provably the frozen scale at `x`;
* `fields_agree`: the ten field values of the moving configuration at `(k, x)` and of the block
  configuration at `x` agree, so `NearRowsBlockTower` applies;
* `agreement_on_block`: the seven equations `NearRowsRetiming.agreement` at a cutoff of the block;
* `agreement_rows_on_block`: `NearRowsRetiming.agreementRows` when the first node cutoff is at
  least `blockLow` and the cutoff `k_N` after the last node is below `blockHigh`;
* `near_rows_of_block`: the literal formula `nearRows (blockGrid g₀ s₀ n₀) N x` from the hypotheses
  of `TerminalScalarReduction.near_bound_of_scalar` under a guard `G`, the guard at the nodes, the
  cap and the two block guards, with no retiming hypothesis;
* `near_rows_of_block_guard`: the same with the guard taken to be the conjunction `nodeGuard` of
  the five hypotheses of the cofinal bound, so that everything is stated at the nodes;
* `positive_grid_of_block`: the consumer `positive_grid` applied to it.

No field of the moving source differs within a block: the mesh, the factorial horizon and the
centre stage depend on the cutoff only through the scale.

Not proved here: the two source guards, the cutoff floor, `1 ≤ M` and the scalar inequality
`scalarAtCutoff` of the cofinal bound (in the context `[G]`, or at every node in the form
`guardRows … nodeGuard`); the cap `k_N ≤ cutoff(x)`; and the two block guards. A window that
crosses a block boundary is not covered: the frozen scale changes there, and so do the mesh, the
horizon and the centres.
-/

set_option autoImplicit false
set_option maxHeartbeats 1600000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.NearRowsBlockGrid

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.AnalyticNumberTheory.GRH (blog)
open GaussianPositiveRealArithmetic (positiveTerms)
open NearRowsBlockAgree (Agree)
open NearRowsBlockScale
  (blockEnd blockStart block_of_cutoff chosen_scale_on_block subst_blockEnd subst_blockStart)
open NearRowsBlockTower
  (FieldsAgree center_neg_agree center_pos_agree mesh_agree source_horizon_agree)
open NearRowsCofinal
  (cutoffCoordinate guardRows movingConfig movingNeg movingPos movingSource scalarAtCutoff)
open NearRowsNodes (integer_cutoff_mono subst_integerCutoff)
open NearRowsRetiming (agreement agreementRows near_rows_of_cofinal_agreement)
open PrimeRemainderAdmissibleScale (chosenNearScale)
open PrimeRemainderCenterName (source)
open PrimeRemainderCofinalNearScale (atNear nearExponent toleranceExponent)
open PrimeRemainderCofinalPlaces (cutoffWithPlaces)
open PrimeRemainderDyadicLaplaceQuadrature
  (Grid argumentBody integerCutoff nearRows positive_grid sourceReady weightBody)
open PrimeRemainderPairedSourceConfiguration (Inputs originalSource)
open PrimeRemainderWindowIntegerSmoothing (at_cutoff_field)
open SignedGammaWindowSelection.Grid (scalarAt subst_scalarAt)

/-! ### Programs of the packed input that read the datum -/

/-- The program of the packed input `(k, x)` that evaluates `f` at the datum `x`. -/
def lift (f : PTm 1) : PTm 1 := scalarAt f (sndT (var 0))

/-- A row body `(i, x)` read at the packed input `(i, (k, x))`. -/
def liftRow (w : PTm 2) : PTm 2 := Syn.subst ![var 0, sndT (var 1)] w

/-- The geometry of a configuration, read at the datum of the packed input. -/
def liftGeometry (g : SignedGammaWindowSelection.Grid) : SignedGammaWindowSelection.Grid where
  scale := lift g.scale
  denominator := lift g.denominator
  order := lift g.order
  growth := lift g.growth
  tolerance := lift g.tolerance
  multiplier := lift g.multiplier
  place := lift g.place
  weight := liftRow g.weight
  fpos := liftRow g.fpos
  fneg := liftRow g.fneg
  gpos := liftRow g.gpos
  gneg := liftRow g.gneg

/-- A configuration read at the datum of the packed input. -/
def liftInputs (s : Inputs) : Inputs where
  geometry := liftGeometry s.geometry
  exponent := lift s.exponent
  leftModulus := lift s.leftModulus
  rightModulus := lift s.rightModulus
  twist := lift s.twist
  length := lift s.length
  externalCutoff := lift s.externalCutoff
  coarseMin := lift s.coarseMin
  logMin := lift s.logMin
  rootMin := lift s.rootMin
  harmonicMin := lift s.harmonicMin

/-! ### The block grid -/

/-- The exponent `t = nearOrder + 1` of the near power bound. -/
def blockOrder (g₀ : Grid) : PTm 1 := succ g₀.nearOrder

/-- The configuration of the cofinal near bound frozen at the representative cutoff `n₀`. -/
def blockConfig (g₀ : Grid) (s₀ : Inputs) (n₀ : PTm 1) : Inputs := atNear s₀ n₀ (blockOrder g₀)

/-- **The block grid.** The node geometry, the near order and the cap of `g₀`, with the twist, the
left modulus, the mesh, the factorial horizon and the centre pair of the frozen configuration. -/
def blockGrid (g₀ : Grid) (s₀ : Inputs) (n₀ : PTm 1) : Grid :=
  { g₀ with
    source := { (originalSource (blockConfig g₀ s₀ n₀) s₀.leftModulus).arithmetic with
      cutoff := g₀.source.cutoff }
    centerNeg := (originalSource (blockConfig g₀ s₀ n₀) s₀.leftModulus).centerNeg
    centerPos := (originalSource (blockConfig g₀ s₀ n₀) s₀.leftModulus).centerPos }

variable {n : ℕ} {Γ : List (Fm PTm n)}

/-- The exponent `e = 62501 + 214 (nearOrder + 1)` of the scale at the datum `x`. -/
def blockExponent (g₀ : Grid) (x : PTm n) : PTm n := scalarAt (nearExponent (blockOrder g₀)) x

/-- The block index `J = ⌊blog n₀(x) / e⌋` of the representative cutoff. -/
def blockIndex (g₀ : Grid) (n₀ : PTm 1) (x : PTm n) : PTm n :=
  quo (blog (scalarAt n₀ x)) (blockExponent g₀ x)

/-- The first cutoff `2 ^ (e J)` of the block. -/
def blockLow (g₀ : Grid) (n₀ : PTm 1) (x : PTm n) : PTm n :=
  blockStart (blockExponent g₀ x) (blockIndex g₀ n₀ x)

/-- The first cutoff `2 ^ (e (J + 1))` after the block. -/
def blockHigh (g₀ : Grid) (n₀ : PTm 1) (x : PTm n) : PTm n :=
  blockEnd (blockExponent g₀ x) (blockIndex g₀ n₀ x)

ipra_subst blockExponent [subst_scalarAt]
ipra_subst blockIndex [subst_scalarAt]
ipra_subst blockLow
ipra_subst blockHigh

/-! ### The field values on a block -/

variable {y y' : PTm n}

/-- A lifted program at the packed input `(k, x)` has the value of the program at `x`. -/
theorem agree_lift (f : PTm 1) (k x : PTm n) : Agree Γ (pairT k x) x (lift f) f :=
  at_cutoff_field f k x

theorem agree_nearExponent {t t' : PTm 1} (h : Agree Γ y y' t t') :
    Agree Γ y y' (nearExponent t) (nearExponent t') := by
  show Γ ⊢[PRAAx] scalarAt (nearExponent t) y ≐ scalarAt (nearExponent t') y'
  ipra_congr (nearExponent (var 0) : PTm 1) with [h] using [scalarAt, nearExponent, PTm.subst_num]

theorem agree_toleranceExponent {t t' : PTm 1} (h : Agree Γ y y' t t') :
    Agree Γ y y' (toleranceExponent t) (toleranceExponent t') := by
  show Γ ⊢[PRAAx] scalarAt (toleranceExponent t) y ≐ scalarAt (toleranceExponent t') y'
  ipra_congr (toleranceExponent (var 0) : PTm 1) with [h]
    using [scalarAt, toleranceExponent, nearExponent, PTm.subst_num]

/-- The value of the chosen scale program. -/
theorem chosen_scale_at (c e : PTm 1) (y : PTm n) :
    scalarAt (chosenNearScale c e) y = chosenNearScale (scalarAt c y) (scalarAt e y) := by
  simp [scalarAt, chosenNearScale]

/-- The cutoff coordinate of the packed input `(k, x)` is `k`. -/
theorem cutoff_coordinate_at (k x : PTm n) :
    Γ ⊢[PRAAx] scalarAt cutoffCoordinate (pairT k x) ≐ k := by
  simpa only [cutoffCoordinate, scalarAt, subst_fstT, Syn.subst_var] using fst_pair (Γ := Γ) k x

theorem block_exponent_positive (g₀ : Grid) (x : PTm n) :
    Γ ⊢[PRAAx] le one (blockExponent g₀ x) := by
  have read : blockExponent g₀ x = num 62501+num 214*scalarAt (blockOrder g₀) x := by
    simp [blockExponent, scalarAt, nearExponent, PTm.subst_num]
  rw [read]
  exact le_trans (Common.one_le_succ (num 62500)) (le_add_right (num 62501) _)

/-- A positive representative cutoff lies in its own block. -/
theorem representative_in_block (g₀ : Grid) (n₀ : PTm 1) (x : PTm n)
    (hn : Γ ⊢[PRAAx] le one (scalarAt n₀ x)) :
    Γ ⊢[PRAAx] le (blockLow g₀ n₀ x) (scalarAt n₀ x) ⋏ lt (scalarAt n₀ x) (blockHigh g₀ n₀ x) :=
  block_of_cutoff (scalarAt n₀ x) (blockExponent g₀ x) hn (block_exponent_positive g₀ x)

/-- **The scale on a block.** At a cutoff `k` of the block of the representative `n₀`, the scale
of the moving configuration at the packed input `(k, x)` is the scale of the block configuration
at `x`. -/
theorem scale_agree (g₀ : Grid) (n₀ : PTm 1) (k x : PTm n)
    (lo : Γ ⊢[PRAAx] le (blockLow g₀ n₀ x) k) (hi : Γ ⊢[PRAAx] lt k (blockHigh g₀ n₀ x)) :
    Agree Γ (pairT k x) x (chosenNearScale cutoffCoordinate (nearExponent (lift (blockOrder g₀))))
      (chosenNearScale n₀ (nearExponent (blockOrder g₀))) := by
  show Γ ⊢[PRAAx]
    scalarAt (chosenNearScale cutoffCoordinate (nearExponent (lift (blockOrder g₀)))) (pairT k x) ≐
      scalarAt (chosenNearScale n₀ (nearExponent (blockOrder g₀))) x
  rw [chosen_scale_at, chosen_scale_at]
  have hk := cutoff_coordinate_at (Γ := Γ) k x
  have he : Γ ⊢[PRAAx] scalarAt (nearExponent (lift (blockOrder g₀))) (pairT k x) ≐
      blockExponent g₀ x := agree_nearExponent (agree_lift (blockOrder g₀) k x)
  have moved : Γ ⊢[PRAAx]
      chosenNearScale (scalarAt cutoffCoordinate (pairT k x))
        (scalarAt (nearExponent (lift (blockOrder g₀))) (pairT k x)) ≐
      chosenNearScale k (blockExponent g₀ x) := by
    ipra_congr (chosenNearScale (var 0) (var 1) : PTm 2) with [hk, he] using [chosenNearScale]
  exact moved.eqTrans (chosen_scale_on_block k (blockExponent g₀ x) (blockIndex g₀ n₀ x)
    (block_exponent_positive g₀ x) lo hi)

/-- **The field values on a block.** -/
theorem fields_agree (g₀ : Grid) (s₀ : Inputs) (n₀ : PTm 1) (k x : PTm n)
    (lo : Γ ⊢[PRAAx] le (blockLow g₀ n₀ x) k) (hi : Γ ⊢[PRAAx] lt k (blockHigh g₀ n₀ x)) :
    FieldsAgree Γ (pairT k x) x (movingConfig (liftInputs s₀) (lift (blockOrder g₀)))
      (blockConfig g₀ s₀ n₀) where
  scale := scale_agree g₀ n₀ k x lo hi
  exponent := agree_toleranceExponent (agree_lift (blockOrder g₀) k x)
  leftModulus := agree_lift s₀.leftModulus k x
  rightModulus := agree_lift s₀.rightModulus k x
  twist := agree_lift s₀.twist k x
  length := agree_lift s₀.length k x
  externalCutoff := agree_lift s₀.externalCutoff k x
  coarseMin := agree_lift s₀.coarseMin k x
  logMin := agree_lift s₀.logMin k x
  harmonicMin := agree_lift s₀.harmonicMin k x

/-! ### Agreement at the cutoffs of a block -/

/-- **Agreement on a block.** At a cutoff `k` of the block, the moving source of the cofinal near
bound at the packed input `(k, x)`, its centres and its exponent have the values stored in the block
grid at `x`. -/
theorem agreement_on_block (g₀ : Grid) (s₀ : Inputs) (n₀ : PTm 1) (k x : PTm n)
    (lo : Γ ⊢[PRAAx] le (blockLow g₀ n₀ x) k) (hi : Γ ⊢[PRAAx] lt k (blockHigh g₀ n₀ x)) :
    Γ ⊢[PRAAx] agreement (blockGrid g₀ s₀ n₀) (liftInputs s₀) (lift (blockOrder g₀)) k x := by
  have h := fields_agree (Γ := Γ) g₀ s₀ n₀ k x lo hi
  have hq : Agree Γ (pairT k x) x (lift s₀.leftModulus) s₀.leftModulus :=
    agree_lift s₀.leftModulus k x
  have twist : Γ ⊢[PRAAx] scalarAt (liftInputs s₀).twist (pairT k x) ≐
      scalarAt (blockGrid g₀ s₀ n₀).source.twist x := agree_lift s₀.twist k x
  have modulus : Γ ⊢[PRAAx] scalarAt (liftInputs s₀).leftModulus (pairT k x) ≐
      scalarAt (blockGrid g₀ s₀ n₀).source.modulus x := hq
  have mesh : Γ ⊢[PRAAx]
      scalarAt (movingSource (liftInputs s₀) (lift (blockOrder g₀))).mesh (pairT k x) ≐
        scalarAt (blockGrid g₀ s₀ n₀).source.mesh x := mesh_agree h hq
  have horizon : Γ ⊢[PRAAx]
      scalarAt (movingSource (liftInputs s₀) (lift (blockOrder g₀))).horizon (pairT k x) ≐
        scalarAt (blockGrid g₀ s₀ n₀).source.horizon x :=
    source_horizon_agree h (lift s₀.leftModulus) s₀.leftModulus
  have neg : Γ ⊢[PRAAx]
      scalarAt (movingNeg (liftInputs s₀) (lift (blockOrder g₀))) (pairT k x) ≐
        scalarAt (blockGrid g₀ s₀ n₀).centerNeg x := center_neg_agree h hq
  have pos : Γ ⊢[PRAAx]
      scalarAt (movingPos (liftInputs s₀) (lift (blockOrder g₀))) (pairT k x) ≐
        scalarAt (blockGrid g₀ s₀ n₀).centerPos x := center_pos_agree h hq
  have order : Γ ⊢[PRAAx] scalarAt (lift (blockOrder g₀)) (pairT k x) ≐
      succ (scalarAt (blockGrid g₀ s₀ n₀).nearOrder x) := by
    have read : scalarAt (blockOrder g₀) x = succ (scalarAt g₀.nearOrder x) := by
      simp only [blockOrder, scalarAt, PTm.subst_succ]
    have moved : Γ ⊢[PRAAx] scalarAt (lift (blockOrder g₀)) (pairT k x) ≐
        scalarAt (blockOrder g₀) x := agree_lift (blockOrder g₀) k x
    rw [read] at moved
    exact moved
  exact .andI twist (.andI modulus (.andI mesh (.andI horizon (.andI neg (.andI pos order)))))

/-- **Agreement at every node of a window inside a block.** -/
theorem agreement_rows_on_block (g₀ : Grid) (s₀ : Inputs) (n₀ : PTm 1) (N x : PTm n)
    (low : Γ ⊢[PRAAx] le (blockLow g₀ n₀ x) (integerCutoff (blockGrid g₀ s₀ n₀) zero x))
    (high : Γ ⊢[PRAAx] lt (integerCutoff (blockGrid g₀ s₀ n₀) N x) (blockHigh g₀ n₀ x)) :
    Γ ⊢[PRAAx] agreementRows (blockGrid g₀ s₀ n₀) (liftInputs s₀) (lift (blockOrder g₀)) N x := by
  refine .allI (.impI ?_)
  have index : (lt (var 0) (Syn.shift N) :: Γ.map Fm.shift) ⊢[PRAAx] lt (var 0) (Syn.shift N) :=
    Prf.hyp0
  have lowS : Γ.map Fm.shift ⊢[PRAAx] le (blockLow g₀ n₀ (Syn.shift x))
      (integerCutoff (blockGrid g₀ s₀ n₀) zero (Syn.shift x)) := by
    simpa only [Fm.shift, Syn.shift, subst_le, subst_blockLow, subst_integerCutoff,
      PTm.subst_zero] using low.shift
  have highS : Γ.map Fm.shift ⊢[PRAAx]
      lt (integerCutoff (blockGrid g₀ s₀ n₀) (Syn.shift N) (Syn.shift x))
        (blockHigh g₀ n₀ (Syn.shift x)) := by
    simpa only [Fm.shift, Syn.shift, subst_lt, subst_blockHigh, subst_integerCutoff] using
      high.shift
  have first := integer_cutoff_mono (blockGrid g₀ s₀ n₀) zero (var 0) (Syn.shift x)
    (zero_le (Γ := lt (var 0) (Syn.shift N) :: Γ.map Fm.shift) (var 0))
  have last := integer_cutoff_mono (blockGrid g₀ s₀ n₀) (var 0) (Syn.shift N) (Syn.shift x)
    (le_of_lt index)
  exact agreement_on_block g₀ s₀ n₀ (integerCutoff (blockGrid g₀ s₀ n₀) (var 0) (Syn.shift x))
    (Syn.shift x) (le_trans lowS.wk first) (lt_of_le_of_lt last highS.wk)

/-! ### The near rows -/

/-- **The near rows on a scale block.** The hypotheses of
`TerminalScalarReduction.near_bound_of_scalar` at the cutoff coordinate under a guard `G`, for the
lifted inputs; the guard at every node; the cap on the cutoff after the last node; and the two
block guards: the first node cutoff is at least the block start and the cutoff after the last node
is below the block end. No retiming hypothesis. -/
theorem near_rows_of_block (g₀ : Grid) (s₀ : Inputs) (n₀ M : PTm 1) (G : Fm PTm 1)
    (srcF : [G] ⊢[PRAAx] source (liftInputs s₀).leftModulus (liftInputs s₀).twist)
    (srcG : [G] ⊢[PRAAx] source (liftInputs s₀).rightModulus (liftInputs s₀).twist)
    (large : [G] ⊢[PRAAx]
      le (cutoffWithPlaces (liftInputs s₀) (lift (blockOrder g₀))) cutoffCoordinate)
    (hM : [G] ⊢[PRAAx] le one M)
    (scalar : [G] ⊢[PRAAx] scalarAtCutoff (liftInputs s₀) (lift (blockOrder g₀)) M)
    (N x : PTm n)
    (cap : Γ ⊢[PRAAx] le (integerCutoff (blockGrid g₀ s₀ n₀) N x)
      (scalarAt (blockGrid g₀ s₀ n₀).source.cutoff x))
    (guard : Γ ⊢[PRAAx] guardRows (blockGrid g₀ s₀ n₀) G N x)
    (low : Γ ⊢[PRAAx] le (blockLow g₀ n₀ x) (integerCutoff (blockGrid g₀ s₀ n₀) zero x))
    (high : Γ ⊢[PRAAx] lt (integerCutoff (blockGrid g₀ s₀ n₀) N x) (blockHigh g₀ n₀ x)) :
    Γ ⊢[PRAAx] nearRows (blockGrid g₀ s₀ n₀) N x :=
  near_rows_of_cofinal_agreement (blockGrid g₀ s₀ n₀) (liftInputs s₀) (lift (blockOrder g₀)) M G
    srcF srcG large hM scalar N x cap guard (agreement_rows_on_block g₀ s₀ n₀ N x low high)

/-- The five hypotheses of the cofinal near bound as one formula in the packed input. -/
def nodeGuard (s : Inputs) (t M : PTm 1) : Fm PTm 1 :=
  source s.leftModulus s.twist ⋏ source s.rightModulus s.twist ⋏
    le (cutoffWithPlaces s t) cutoffCoordinate ⋏ le one M ⋏ scalarAtCutoff s t M

/-- **The near rows on a scale block, all hypotheses at the nodes.** At the packed input of every
node: the two source guards, the cutoff floor, `1 ≤ M` and the scalar inequality. -/
theorem near_rows_of_block_guard (g₀ : Grid) (s₀ : Inputs) (n₀ M : PTm 1) (N x : PTm n)
    (cap : Γ ⊢[PRAAx] le (integerCutoff (blockGrid g₀ s₀ n₀) N x)
      (scalarAt (blockGrid g₀ s₀ n₀).source.cutoff x))
    (guard : Γ ⊢[PRAAx] guardRows (blockGrid g₀ s₀ n₀)
      (nodeGuard (liftInputs s₀) (lift (blockOrder g₀)) M) N x)
    (low : Γ ⊢[PRAAx] le (blockLow g₀ n₀ x) (integerCutoff (blockGrid g₀ s₀ n₀) zero x))
    (high : Γ ⊢[PRAAx] lt (integerCutoff (blockGrid g₀ s₀ n₀) N x) (blockHigh g₀ n₀ x)) :
    Γ ⊢[PRAAx] nearRows (blockGrid g₀ s₀ n₀) N x := by
  have all : [nodeGuard (liftInputs s₀) (lift (blockOrder g₀)) M] ⊢[PRAAx]
      (source (liftInputs s₀).leftModulus (liftInputs s₀).twist ⋏
        source (liftInputs s₀).rightModulus (liftInputs s₀).twist ⋏
        le (cutoffWithPlaces (liftInputs s₀) (lift (blockOrder g₀))) cutoffCoordinate ⋏
        le one M ⋏ scalarAtCutoff (liftInputs s₀) (lift (blockOrder g₀)) M) := Prf.hyp0
  exact near_rows_of_block g₀ s₀ n₀ M (nodeGuard (liftInputs s₀) (lift (blockOrder g₀)) M)
    all.andE₁ all.andE₂.andE₁ all.andE₂.andE₂.andE₁ all.andE₂.andE₂.andE₂.andE₁
    all.andE₂.andE₂.andE₂.andE₂ N x cap guard low high

/-- The positivity of the quadrature terms of the block grid. -/
theorem positive_grid_of_block (g₀ : Grid) (s₀ : Inputs) (n₀ M : PTm 1) (N x : PTm n)
    (ready : Γ ⊢[PRAAx] sourceReady (blockGrid g₀ s₀ n₀) x)
    (cap : Γ ⊢[PRAAx] le (integerCutoff (blockGrid g₀ s₀ n₀) N x)
      (scalarAt (blockGrid g₀ s₀ n₀).source.cutoff x))
    (guard : Γ ⊢[PRAAx] guardRows (blockGrid g₀ s₀ n₀)
      (nodeGuard (liftInputs s₀) (lift (blockOrder g₀)) M) N x)
    (low : Γ ⊢[PRAAx] le (blockLow g₀ n₀ x) (integerCutoff (blockGrid g₀ s₀ n₀) zero x))
    (high : Γ ⊢[PRAAx] lt (integerCutoff (blockGrid g₀ s₀ n₀) N x) (blockHigh g₀ n₀ x)) :
    Γ ⊢[PRAAx] positiveTerms (weightBody (blockGrid g₀ s₀ n₀)) N x ⋏
      positiveTerms (argumentBody (blockGrid g₀ s₀ n₀)) N x :=
  positive_grid (blockGrid g₀ s₀ n₀) N x ready
    (near_rows_of_block_guard g₀ s₀ n₀ M N x cap guard low high)

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.NearRowsBlockGrid
