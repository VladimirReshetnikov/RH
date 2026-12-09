import IPRADerivations.AnalyticNumberTheory.GRH.Completion.JoinNoGoMass
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.OneBlockJoin
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.WideCapCoefficients

/-!
# The stage-zero germ cap against the mass of the joined grid

`OneBlockJoin.one_block_contradiction` assumes, at the stage zero, the cap `|C₀| ≤ c` of the germ on
the disk `|z| ≤ 32` (from `germs`) and the agreement `|F₀ - C₀| ≤ 2^(-p₀)` of the Taylor polynomial
of the anchored quadrature with the germ on `|z| ≤ 1/8` (`initial`). Through the existing Cauchy
estimate (`FinitePolePilotBox.transform_bound`) these two bound the positive quadrature at
displacement one: `S = ∑_(i<M) w_i E_(d+1)(α_i) ≤ 2 (c + 1)` on every prefix `M` of the window. On
the other hand the anchored kernel is measured from the anchor `2^r b = b n₀/2`, one doubling below
the first node, so the first `2 · 2^r b` nodes (the real points `y ∈ [2^(r+1) - 1, 2^(r+2) - 1]`)
carry the mass `≥ 2^(r+1) · 2^(-h) · 2^(-K)` once the kernels are at least `2^(-K)` there
(`JoinNoGoMass.split_mass` with `H = 2^h`, `h = ⌊r/2⌋ + 3`). The anchor exponent `r = e M - 1` is
astronomically large compared with `c`, `T`, `u`, which yields the contradiction.

Results (arbitrary terms, arbitrary context):

* `cap_mass_false`: for a positive quadrature, the germ cap `B` on radius 32, the initial agreement
  at precision `p ≥ 4(d+1)`, and a lower bound `S_M ≥ A/Bd` with `(2(B+1)+1) Bd ≤ A`: `⊥`;
* `join_rooms`: the two node conditions of the density floor (`lowRoom`, `highRoom`) on the window
  of `2 · 2^(c+r)` nodes of the stage family at the stage zero, for every grid with `anchorRoom`
  and `r ≥ 6`;
* `anchor_large`: `r ≥ 6` for the anchor of the joined grid;
* `join_cap_false`: the near-row hypotheses (i) of `one_block_contradiction` with `hv`, `1 ≤ T(x)`,
  the stage-zero germ data (`hC₀`, the canonical coefficients and the cap `c` of `C₀` on radius 32),
  `initial`, a kernel floor `κ_i ≥ 1/K` on the first `2 · 2^(c+r)` nodes of the anchored stage
  zero, and the arithmetic condition `(2(c+1)+1) · 2^h · K ≤ 2 · 2^r` derive every formula.

Not proved here (explicit hypotheses of `join_cap_false`): the kernel floor `kfloor` and the
arithmetic condition `room`; see `JoinNoGoRoom` for `room` from the definitions of the grid.
-/

set_option autoImplicit false
set_option maxHeartbeats 1600000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.JoinNoGoCap

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.BackwardDemand (horizon horizon_step)
open LeanProofs.IPRA.Foundations.SequenceComposition (length)
open GaussianCoefficientNameBounds (unit unit_positive)
open GaussianDominantPairAlgebra (radiusPoint radius_bounded)
open GaussianPositiveRealArithmetic (positiveTerms)
open GaussianRationalFiniteSum (sum)
open GaussianRationalLowerBounds (lower)
open GaussianRationalMetric (bounded)
open PrimeRemainderDyadicLaplaceQuadrature (Grid nodeDen sourceReady nearRows argumentBody)
open PrimeRemainderLaplaceCoefficientBuffer (buffer)
open PrimeRemainderLaplaceCauchyDiskCaps (canonicalCoefficients caps_from_disk_comparisons)
open PrimeRemainderPositiveLaplaceCauchyPayment (shifted_prefix_cap_from_cauchy)
open PrimeRemainderCenterName (source)
open PrimeRemainderPairedSourceConfiguration (Inputs)
open SignedGammaWindowSelection.Grid (scalarAt)
open FinitePolePilotBox (phaseBody phaseBounds phase_cap bound_against_witness)
open FinitePolePilotChain (diskCap)
open FinitePolePilotDisk (innerAgreement germ_circle initial_circle)
open FinitePolePilotTail (positive_terms_mono)
open ActualScheduleClock (degreeProgram)
open ActualScheduleWindow (windowAt window_at)
open ActualScheduleFamily (stageGrid at_stage source_ready_stage)
open BlockCoverStage (node_den_stage near_rows_stage)
open NearRowsBlockGrid (lift liftInputs)
open NearRowsCofinal (guardRows scalarAtCutoff)
open ChartRecentringGuard (constantCap capAt)
open AnchoredChainGrid (anchorGrid anchorRoom anchor_den_at anchoredStage anchored_positive_grid splitWeightBody)
open ContinuationAssembly (saturatedGrid contSlack contDemand firstDemand)
open OneBlockRows (oneOrder one_block_inputs)
open OneBlockJoin (joinBound joinInputs joinGrid joinAnchor joinStage joinWindowProgram joinWeight joinArgument
  joinWindow)
open JoinNoGoOrder (lower_mono)
open JoinNoGoMass (unitPhase unit_phase_at kernelFloor lowRoom highRoom split_mass)

variable {n : ℕ} {Γ : List (Fm PTm n)}
local notation "𝔞" t:max => Groth.ι (Q.mk Γ t)

/-! ### The cap against a mass bound -/

theorem unit_phase_bounds (M x : PTm n) : Γ ⊢[PRAAx] phaseBounds unitPhase M x := by
  unfold phaseBounds
  refine .allI (.impI ?_)
  rw [unit_phase_at]
  exact radius_bounded one one (le_refl one)

/-- **The germ cap and the initial agreement bound every mass.** A lower bound `A/Bd` of the
displacement-one quadrature on a prefix `M ≤ N` of the window `N` with `(2(B+1)+1) Bd ≤ A` is
contradictory. -/
theorem cap_mass_false (weight argument : PTm 2) (M N d y C B p A Bd : PTm n) (φ : Fm PTm n)
    (hMN : Γ ⊢[PRAAx] le M N) (hw : Γ ⊢[PRAAx] positiveTerms weight N y)
    (ha : Γ ⊢[PRAAx] positiveTerms argument N y)
    (hC : Γ ⊢[PRAAx] length C ≐ succ d) (hcan : Γ ⊢[PRAAx] canonicalCoefficients C d (succ d))
    (germ : Γ ⊢[PRAAx] diskCap C (num 32) one B one)
    (initial : Γ ⊢[PRAAx] innerAgreement (buffer weight argument d N y) C p)
    (hpay : Γ ⊢[PRAAx] le (num 4*succ d) p)
    (hBd : Γ ⊢[PRAAx] le one Bd)
    (mass : Γ ⊢[PRAAx] lower (sum (phaseBody unitPhase weight argument) M (pairT (succ d) y)) A Bd)
    (room : Γ ⊢[PRAAx] le (succ (two*(B+one))*Bd) A) : Γ ⊢[PRAAx] φ := by
  have germ4 := WideCapCoefficients.pilot_cap C B germ
  have cap : Γ ⊢[PRAAx] bounded (sum (phaseBody unitPhase weight argument) M (pairT (succ d) y)) (two*(B+one)) one :=
    phase_cap unitPhase weight argument M (succ d) y (two*(B+one))
      (positive_terms_mono weight M N y hMN hw) (positive_terms_mono argument M N y hMN ha) (unit_phase_bounds M y)
      (shifted_prefix_cap_from_cauchy weight argument M N (succ d) y B p hMN hw ha hpay
        (caps_from_disk_comparisons weight argument N (succ d) y C d B p (le_refl _) hC hcan hw ha
          (germ_circle C B germ4) (initial_circle _ C p initial)))
  have low := lower_mono _ A Bd (succ (two*(B+one))) one hBd (le_refl one) mass
    (le_congr (.eqRefl _) (Common.mul_one_right A).eqSymm room)
  exact bound_against_witness _ (two*(B+one)) (succ (two*(B+one))) φ cap low (le_refl _)

/-! ### The node conditions on the anchored window -/

/-- The arithmetic of the two node conditions, for `b = 2^c`, `H = 2^h`, `h = ⌊R/2⌋ + 3`, the
anchor room `2^(c+R) ≤ o + b ≤ 2 · 2^(c+R)` and `R ≥ 6`. -/
theorem rooms_arith (c R o j : PTm n)
    (r1 : Γ ⊢[PRAAx] le (pw two (c+R)) (o+pw two c)) (r2 : Γ ⊢[PRAAx] le (o+pw two c) (two*pw two (c+R)))
    (hr6 : Γ ⊢[PRAAx] le (num 6) R) :
    Γ ⊢[PRAAx] le (pw two (quo R two+num 3)*pw two c) (pw two c+o) ⋏
      le (pw two (succ (j+succ j))*pw (pw two c+(o+two*pw two (c+R))) j)
        (pw (pw two (quo R two+num 3)) (succ (j+succ j))*pw (pw two c) j) := by
  have h2 : Γ ⊢[PRAAx] (two : PTm n) ≐ succ one := .eqRefl _
  have hq2 : Γ ⊢[PRAAx] le (two*quo R two) R := Division.mul_quo_le h2
  have hlt : Γ ⊢[PRAAx] le (succ R) (two*succ (quo R two)) := Division.lt_mul_succ_quo h2
  have hq : Γ ⊢[PRAAx] le R (succ (two*quo R two)) := by ipra_le sl hlt
  have hhr : Γ ⊢[PRAAx] le (quo R two+num 3) R :=
    Common.mul_cancel_le Common.one_le_two
      (by ipra_le sl hq2+sl hr6 : Γ ⊢[PRAAx] le (two*(quo R two+num 3)) (two*R))
  have hhc : Γ ⊢[PRAAx] le (quo R two+num 3+c) (c+R) := by ipra_le sl hhr
  have lowB : Γ ⊢[PRAAx] le (pw two (quo R two+num 3)*pw two c) (pw two c+o) :=
    le_trans (le_congr (pw_add two _ c) (.eqRefl _) (pw_le_pw_exp Common.one_le_two hhc))
      (le_congr (.eqRefl _) (add_comm _ _) r1)
  have eX : Γ ⊢[PRAAx] pw two (c+R) ≐ pw two c*pw two R := pw_add two c R
  have e4 : Γ ⊢[PRAAx] pw two (succ (succ R)) ≐ pw two R*two*two :=
    (pw_succ two (succ R)).eqTrans (congrMul (pw_succ two R) (.eqRefl two))
  have hsum : Γ ⊢[PRAAx] le (pw two c+(o+two*pw two (c+R))) (pw two (succ (succ R))*pw two c) := by
    ipra_le sl r2 with -4*natEq eX+𝔞 (pw two c)*natEq e4
  have hexp : Γ ⊢[PRAAx] le (succ (j+succ j)+succ (succ R)*j) ((quo R two+num 3)*succ (j+succ j)) := by
    ipra_le 𝔞 j*sl hq+2*𝔞 (quo R two)+𝔞 j+4
  have hpowB : Γ ⊢[PRAAx] le (pw (pw two c+(o+two*pw two (c+R))) j) (pw two (succ (succ R)*j)*pw (pw two c) j) :=
    le_congr (.eqRefl _) ((pw_mul_bases _ (pw two c) j).eqTrans (congrMul (pw_pow two _ j) (.eqRefl _)))
      (pw_le_pw j hsum)
  have hpowE : Γ ⊢[PRAAx] le (pw two (succ (j+succ j))*pw two (succ (succ R)*j))
      (pw (pw two (quo R two+num 3)) (succ (j+succ j))) :=
    le_congr (pw_add two _ _) (pw_pow two _ _).eqSymm (pw_le_pw_exp Common.one_le_two hexp)
  refine .andI lowB ?_
  exact le_trans (mul_le_mul_left (pw two (succ (j+succ j))) hpowB)
    (le_congr (by ipra_ring) (.eqRefl _) (mul_le_mul_right (pw (pw two c) j) hpowE))

/-- **The two node conditions** on the first `2 · 2^(c+r)` nodes of the stage family at the stage
zero, for `H = 2^h`, `h = ⌊r/2⌋ + 3`, from `anchorRoom` and `r ≥ 6`. -/
theorem join_rooms (G : Grid) (r : PTm 1) (x K : PTm n) (room : Γ ⊢[PRAAx] anchorRoom G r x)
    (hr6 : Γ ⊢[PRAAx] le (num 6) (scalarAt r x)) (hK : Γ ⊢[PRAAx] le one K) :
    Γ ⊢[PRAAx] lowRoom (stageGrid G) (pw two (quo (scalarAt r x) two+num 3)) K (pairT zero x) ⋏
      highRoom (stageGrid G) (two*pw two (scalarAt G.gridClock x+scalarAt r x))
        (pw two (quo (scalarAt r x) two+num 3)) (pairT zero x) := by
  have ar := rooms_arith (scalarAt G.gridClock x) (scalarAt r x) (scalarAt G.offset x) (scalarAt G.nearOrder x)
    room.andE₁ room.andE₂ hr6
  have eb : Γ ⊢[PRAAx] nodeDen (stageGrid G) (pairT zero x) ≐ pw two (scalarAt G.gridClock x) :=
    node_den_stage G zero x
  have eo : Γ ⊢[PRAAx] scalarAt (stageGrid G).offset (pairT zero x) ≐ scalarAt G.offset x := at_stage G.offset zero x
  have ej : Γ ⊢[PRAAx] scalarAt (stageGrid G).nearOrder (pairT zero x) ≐ scalarAt G.nearOrder x :=
    at_stage G.nearOrder zero x
  have ew := congrSucc (congrAdd ej (congrSucc ej))
  refine .andI (.andI (pw_one_le Common.one_le_two _) (.andI hK
    (le_congr (congrMul (.eqRefl _) eb.eqSymm) (congrAdd eb.eqSymm eo.eqSymm) ar.andE₁))) ?_
  exact le_congr (congrMul (congrAp2 powF ew.eqSymm (.eqRefl two))
      (congrAp2 powF ej.eqSymm (congrAdd eb.eqSymm (congrAdd eo.eqSymm (.eqRefl _)))))
    (congrMul (congrAp2 powF ew.eqSymm (.eqRefl _)) (congrAp2 powF ej.eqSymm eb.eqSymm)) ar.andE₂

/-- **The anchor exponent of the joined grid is at least `6`** (it is `e M - 1 ≥ 62500`). -/
theorem anchor_large (g : Grid) (s₀ : Inputs) (c T P : PTm 1) (x : PTm n) :
    Γ ⊢[PRAAx] le (num 6) (scalarAt (joinAnchor g s₀ c T P) x) := by
  let F := joinBound g c T P
  let g₁ := OneBlockChoice.orderGrid (saturatedGrid g T) F
  let L₁ := OneBlockChoice.oneFloor (saturatedGrid g T) (joinInputs g s₀ c T P) F
  show Γ ⊢[PRAAx] le (num 6) (scalarAt (AnchoredChainFrozen.frozenAnchor g₁ F L₁) x)
  rw [AnchoredChainFrozen.frozen_anchor_at]
  let e := scalarAt (BlockGridChoice.scaleExponent g₁) x
  let M := scalarAt (BlockGridChoice.blockNumber g₁ F L₁) x
  have he : Γ ⊢[PRAAx] le (num 62501) e := BlockGridChoice.exponent_large g₁ x
  have hM : Γ ⊢[PRAAx] le one M := by
    show Γ ⊢[PRAAx] le one (scalarAt (BlockGridChoice.blockNumber g₁ F L₁) x)
    rw [BlockGridChoice.block_number_at]; exact Common.one_le_succ _
  have hX : Γ ⊢[PRAAx] le (num 62501) (e*M) := by ipra_le sl he*𝔞 M+62501*sl hM
  have hX1 : Γ ⊢[PRAAx] le one (e*M) := by ipra_le sl hX+62500
  have hp : Γ ⊢[PRAAx] e*M ≐ succ (pred (e*M)) := (ActualScheduleWindow.succ_pred hX1).eqSymm
  ipra_le sl hX+62494 with -natEq hp

/-! ### The joined grid -/

/-- The number of nodes of the mass estimate on the joined grid: `2 · 2^(c+r)`. -/
abbrev massWindow (g : Grid) (s₀ : Inputs) (c T P : PTm 1) (x : PTm n) : PTm n :=
  two*pw two (scalarAt (joinGrid g s₀ c T P).gridClock x+scalarAt (joinAnchor g s₀ c T P) x)

/-- The exponent `h = ⌊r/2⌋ + 3` of the density floor `2^(-h)`. -/
abbrev massExponent (g : Grid) (s₀ : Inputs) (c T P : PTm 1) (x : PTm n) : PTm n :=
  quo (scalarAt (joinAnchor g s₀ c T P) x) two+num 3

/-- **The stage-zero cap of the joined grid is contradictory.** The near rows (i) of
`one_block_contradiction` with `hv`, `1 ≤ T(x)`, the stage-zero germ (`hC₀`, `hcan₀` and the cap
`cap₀ : |C₀| ≤ c(x)` on radius 32, the parts of `germs` at the stage zero), `initial`, the kernel
floor `kfloor` (`κ_i ≥ 1/K` on the first `2 · 2^(c+r)` nodes of the anchored stage zero) and the
arithmetic condition `room : (2(c(x)+1)+1) · 2^h · K ≤ 2 · 2^r` derive every formula. -/
theorem join_cap_false (g : Grid) (s₀ : Inputs) (M c T P : PTm 1) (G : PTm 3) (x K : PTm n) (φ : Fm PTm n)
    (srcF : Γ ⊢[PRAAx] source (scalarAt s₀.leftModulus x) (scalarAt s₀.twist x))
    (srcG : Γ ⊢[PRAAx] source (scalarAt s₀.rightModulus x) (scalarAt s₀.twist x))
    (unitAtNodes : Γ ⊢[PRAAx] guardRows (joinGrid g s₀ c T P) (le one M) (joinWindow g s₀ c T P x) x)
    (scalar : Γ ⊢[PRAAx] guardRows (joinGrid g s₀ c T P)
      (scalarAtCutoff (liftInputs (joinInputs g s₀ c T P)) (lift (oneOrder (saturatedGrid g T) (joinBound g c T P))) M)
      (joinWindow g s₀ c T P x) x)
    (hv : Γ ⊢[PRAAx] le one (scalarAt g.shiftDenominator x))
    (hT : Γ ⊢[PRAAx] lt zero (scalarAt T x))
    (hC₀ : Γ ⊢[PRAAx] length (inst3 G zero (firstDemand g c T P x) x) ≐
      succ (inst3 degreeProgram zero (firstDemand g c T P x) x))
    (hcan₀ : Γ ⊢[PRAAx] canonicalCoefficients (inst3 G zero (firstDemand g c T P x) x)
      (inst3 degreeProgram zero (firstDemand g c T P x) x) (succ (inst3 degreeProgram zero (firstDemand g c T P x) x)))
    (cap₀ : Γ ⊢[PRAAx] diskCap (inst3 G zero (firstDemand g c T P x) x) (num 32) one (capAt c x) one)
    (initial : Γ ⊢[PRAAx] innerAgreement
      (buffer (joinWeight g s₀ c T P) (joinArgument g s₀ c T P)
        (inst3 degreeProgram zero (firstDemand g c T P x) x)
        (inst3 (joinWindowProgram g s₀ c T P) zero (firstDemand g c T P x) x)
        (pairT zero x))
      (inst3 G zero (firstDemand g c T P x) x) (firstDemand g c T P x))
    (hK : Γ ⊢[PRAAx] le one K)
    (kfloor : Γ ⊢[PRAAx] kernelFloor (joinStage g s₀ c T P) (massWindow g s₀ c T P x) (pairT zero x) K)
    (room : Γ ⊢[PRAAx] le (succ (two*(capAt c x+one))*(pw two (massExponent g s₀ c T P x)*K))
      (two*pw two (scalarAt (joinAnchor g s₀ c T P) x))) :
    Γ ⊢[PRAAx] φ := by
  let G₀ := joinGrid g s₀ c T P
  let r := joinAnchor g s₀ c T P
  let cap := constantCap c
  let ex := contSlack g c
  let F := joinBound g c T P
  let fd := firstDemand g c T P x
  let d₀ := inst3 degreeProgram zero fd x
  let N₀ := inst3 (joinWindowProgram g s₀ c T P) zero fd x
  let cg := scalarAt G₀.gridClock x
  let R := scalarAt r x
  let N' := massWindow g s₀ c T P x
  let H := pw two (massExponent g s₀ c T P x)
  -- the density inputs at the stage zero
  have inputs := one_block_inputs (saturatedGrid g T) (joinInputs g s₀ c T P) F M x srcF srcG unitAtNodes scalar hv
  have ready : Γ ⊢[PRAAx] sourceReady G₀ x := inputs.andE₁
  have rowsW : Γ ⊢[PRAAx] nearRows G₀ (joinWindow g s₀ c T P x) x := inputs.andE₂.andE₁
  have hF : Γ ⊢[PRAAx] le (BlockCoverFloor.scheduleFloor cap ex (scalarAt T x) (scalarAt P x) zero x) (scalarAt F x) :=
    BlockNodesGuard.demand_floor _ _ T P x
  have rowsA : Γ ⊢[PRAAx] nearRows G₀ (windowAt (anchoredStage G₀ r) (scalarAt F x) x) x :=
    ActualLaplaceFloor.near_prefix _ _ _ x
      (OneBlockJoinClock.anchored_window_top (saturatedGrid g T) s₀ F _ x (le_refl _)) rowsW
  have hN₀ : Γ ⊢[PRAAx] le N₀ (windowAt (anchoredStage G₀ r) (scalarAt F x) x) :=
    OneBlockJoinWindows.anchored_window_le G₀ r cap ex (scalarAt T x) (scalarAt P x) zero x (scalarAt F x)
      (zero_le _) hF
  have rows0 : Γ ⊢[PRAAx] nearRows (stageGrid G₀) N₀ (pairT zero x) :=
    near_rows_stage G₀ N₀ zero x (ActualLaplaceFloor.near_prefix G₀ N₀ _ x hN₀ rowsA)
  have sready : Γ ⊢[PRAAx] sourceReady (stageGrid G₀) (pairT zero x) := source_ready_stage G₀ zero x ready
  have pos := anchored_positive_grid G₀ r N₀ zero x sready rows0
  -- the window of the mass estimate lies in the stage-zero window
  have hden : Γ ⊢[PRAAx] nodeDen (anchoredStage G₀ r) (pairT zero x) ≐ pw two (cg+R) := by
    have h := node_den_stage (Γ := Γ) (anchorGrid G₀ r) zero x
    rw [anchor_den_at] at h
    exact h
  have hN'N₀ : Γ ⊢[PRAAx] le N' N₀ := by
    show Γ ⊢[PRAAx] le N' (inst3 (ActualScheduleWindow.windowProgram (anchoredStage G₀ r) cap) zero fd x)
    rw [window_at]
    have hd : Γ ⊢[PRAAx] le one (ActualScheduleWindow.doublings (anchoredStage G₀ r)
        (ActualScheduleWindow.floorAt cap zero fd x) x) :=
      le_trans Common.one_le_two (le_add_right _ _)
    exact le_congr (.eqRefl _) (congrMul (.eqRefl _) hden.eqSymm)
      (mul_le_mul_right _ (le_base_pw hd))
  -- the node conditions and the mass
  have rooms := join_rooms G₀ r x K (OneBlockJoinClock.clock_anchor_room (saturatedGrid g T) s₀ F x)
    (anchor_large g s₀ c T P x) hK
  have mass := split_mass (stageGrid G₀) (anchoredStage G₀ r) N' d₀ (pairT zero x) H K sready
    (ActualLaplaceFloor.near_prefix _ N' N₀ _ hN'N₀ rows0) rooms.andE₁ rooms.andE₂ kfloor
    (positive_terms_mono _ N' N₀ _ hN'N₀ pos.andE₂)
  -- the payment `4 (d₀ + 1) ≤ p₀`
  let k₁ := horizon (contDemand g c) (scalarAt T x) (scalarAt P x) (succ zero) x
  have hstep : Γ ⊢[PRAAx] fd ≐ ap3 (contDemand g c) zero k₁ x := horizon_step _ _ _ zero x hT
  have hdem := ActualScheduleClock.demand_at (Γ := Γ) cap ex zero k₁ x
  have ht : Γ ⊢[PRAAx] le one (ActualScheduleClock.tail cap zero k₁ x) := le_add_left one _
  have h5' : Γ ⊢[PRAAx] le (num 5) (num 10*ActualScheduleClock.halfDegree cap ex zero k₁ x) := by
    show Γ ⊢[PRAAx] le (num 5) (num 10*(num 4*ActualScheduleClock.tail cap zero k₁ x+k₁+inst3 ex zero k₁ x))
    ipra_le 40*sl ht+35+10*𝔞 k₁+10*𝔞 (inst3 ex zero k₁ x)
  have h5 : Γ ⊢[PRAAx] le (num 5) fd := le_congr (.eqRefl _) (hstep.eqTrans hdem).eqSymm h5'
  have hpay : Γ ⊢[PRAAx] le (num 4*succ d₀) fd :=
    le_trans (by ipra_le 𝔞 d₀+1) (ActualScheduleClock.final_payment zero fd x h5)
  -- the arithmetic of the bound
  let Bd := nodeDen (stageGrid G₀) (pairT zero x)*H*K
  have eb : Γ ⊢[PRAAx] nodeDen (stageGrid G₀) (pairT zero x) ≐ pw two cg := node_den_stage G₀ zero x
  have hBd : Γ ⊢[PRAAx] le one Bd :=
    Common.one_le_mul _ _ (Common.one_le_mul _ _ (unit_positive _) (pw_one_le Common.one_le_two _)) hK
  have roomB : Γ ⊢[PRAAx] le (succ (two*(capAt c x+one))*Bd) N' := by
    have m := mul_le_mul_right (pw two cg) room
    refine le_congr ?_ ?_ m
    · exact (by ipra_ring : Γ ⊢[PRAAx] succ (two*(capAt c x+one))*(H*K)*pw two cg ≐
          succ (two*(capAt c x+one))*(pw two cg*H*K)).eqTrans
        (congrMul (.eqRefl _) (congrMul (congrMul eb.eqSymm (.eqRefl H)) (.eqRefl K)))
    · exact (by ipra_ring : Γ ⊢[PRAAx] two*pw two R*pw two cg ≐ two*(pw two cg*pw two R)).eqTrans
        (congrMul (.eqRefl two) (pw_add two cg R).eqSymm)
  exact cap_mass_false (joinWeight g s₀ c T P) (joinArgument g s₀ c T P) N' N₀ d₀ (pairT zero x)
    (inst3 G zero fd x) (capAt c x) fd N' Bd φ hN'N₀ pos.andE₁ pos.andE₂ hC₀ hcan₀ cap₀ initial hpay hBd mass roomB

#print axioms cap_mass_false
#print axioms join_rooms
#print axioms anchor_large
#print axioms join_cap_false

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.JoinNoGoCap
