import IPRADerivations.AnalyticNumberTheory.GRH.Completion.DecayScheduleChain
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.DecayScheduleHarmonic
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TwistScheduleSmall

/-!
# The twisted Mellin identity within `2^{-m}`, with decaying endpoints and a grid clock

`TwistScheduleSmall.mellin_against_twisted_small` pays the quadrature error with `quadratureError·2^{m+3} ≤ E`,
which together with `E^W ≤ N` forces an empty source (`TwistGridObstruction`). This module runs the same schedule on
`DecayScheduleChain.mellin_against_twisted_decay`, with the grid budget `G = sourceMass` and a chosen grid clock.
The choices (`m' = m + 1`, `B = b²`, `N` the source cutoff, `N ≤ 2^l`):

* the cost of the quadrature `quadratureCost R B T = primitiveCost R B T + cost B T + (R + 1)`;
* the grid clock `v = gridLevel E N l (quadratureCost R B E^W) = bl(E·(N·2(l+4))·quadratureCost)`
  (`DecayScheduleHarmonic`); it pays `gridPaid` at `G = S` and the radius condition `R + 1 ≤ 2^v` of `ready`;
* the requested precision: any `r ≥ decayPrecisionLevel q d b E W m' r₀ v`, which is
  `twistPrecisionLevel q d b E W m' r₀` plus `bl(E^W·E)` (the observation clock of the decaying endpoint) plus
  `v + v` (the condition `2v ≤ p` of `ready`);
* the cutoff base `E`: any `E ≥ (count q + 1)·(2(l+4)·12B + 1)·2^{m'+2}` (`hEd`) and `E ≥ 2^{2t}` (`hEt`);
  the first bound involves the cutoff only through `l` (`N ≤ 2^l`), not the mesh or the precision.

Results:

* `ready_of_point`: `ready` from the four point conditions (separation of `z/B` and of the shifted point, the two
  radius conditions on `R`), the zero offset, the grid clock and the precision level.
* `mellin_against_twisted_decay_small`: under these choices,

      dist((count q + 1)·Q_d, I·(Σ_o −P_o'/P_o(s) + principalName − Σ_o −P_{e_o}'/P_{e_o}(s))) ≤ 2^{-m}.

Not proved here (explicit hypotheses of `mellin_against_twisted_decay_small`): the conditions on the point, the
level and the twist (`hq`, `hd`, `ho`, `hc`, `hb`, `ha`, `h3`, `hj`, `hH`, `hWb`), the four point conditions
`hpoint` of `ready` and `hR`, the zero offset and the covering of the panels (`zeroOffset`, `cover`), the matching
of the Mellin data (`hP`, `hZ`, `hB`, `twist`, `modulus`, `mesh`), the horizon `M·2^{4N} ≤ Hz` (`hCheb`), the cutoff
conditions `E^W ≤ N ≤ 2^l` (`hT`, `hl`), the grid clock `hv`, the precision `hr`, and the lower bounds `hEd`,
`hEt` on `E`. A choice of `E` meeting `hEd` and `hEt` is `DecayScheduleFeasible`.
-/

set_option autoImplicit false
set_option maxHeartbeats 2400000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.DecayScheduleSmall

open_ipra
open LeanProofs.IPRA.Analysis
open GaussianCoefficientNameBounds (unit unit_positive)
open GaussianExponentialReference (unit_monotone)
open GaussianGammaEulerHeadShift (shifted)
open GaussianNamedDifferenceQuotient (separated)
open GaussianRationalHorner (qmul qadd)
open GaussianRationalMetric (distanceBounded qsub)
open GaussianRationalDistanceOrder (distance_radius_mono)
open GaussianRationalFiniteSum (sum)
open GaussianRootSchedule (binaryLength binary_length_correct)
open GaussianDyadicRowTail (cutoff)
open GeneratedExponentTables (count)
open DecayScheduleChain (mellin_against_twisted_decay)
open DecayScheduleHarmonic (gridLevel grid_paid_of_level decay_error_small_cutoff)
open MellinBridgeClassSum (chainDen)
open MellinBridgePower (mellinPoint atomFactor)
open MellinCostSchedule (pays head_precision_later head_cutoff_large power_cutoff_large)
open MellinCostSmall (chain_small)
open MellinTwistModel (twistedCharacterSum)
open MellinTwistPrincipal (principalName)
open PrimeRemainderDyadicLaplaceQuadrature (Grid)
open PrimeRemainderMellinActivePrimitive (primitiveCost)
open PrimeRemainderMellinCutoffKernel (cost)
open PrimeRemainderMellinDirichletPrefix (panels mesh_starts_at_one mesh_ends_at_cutoff)
open PrimeRemainderMellinPrimePrimitive (ready)
open PrimeRemainderMellinPrimeRows (sourceMass source_mass_positive)
open PrimeRemainderMellinPrimeTranspose (covers nodeBody)
open PrimeWindowTowerCharactersSum (characterSum)
open QuadraticRightBoxGrid (centeredVertex)
open SignedGammaWindowSelection.Grid (scalarAt)
open StageOneOverlapClassSum (headPrecision)
open TwistScheduleErrors (twistColumnLevel twist_phase_fits relative_column_fits twist_class_small
  twist_bridge_small principal_cutoff principal_clock principal_small)
open TwistScheduleSmall (twistStage twistTailLevel twistPrecisionLevel level_bridge level_column level_tail
  level_twist level_relative level_moment_cutoff level_moment_clock combine_small)

variable {n : ℕ} {Γ : List (Fm PTm n)}

/-! ### The parameter programs -/

/-- The cost of the quadrature, with the radius: `primitiveCost + cost + (R + 1)`. -/
def quadratureCost (R B T : PTm n) : PTm n := primitiveCost R B T+cost B T+(R+one)

/-- The lower bound of the requested precision: the twisted level, the observation clock of the decaying
endpoint `bl(E^W·E)`, and twice the grid clock `v`. -/
def decayPrecisionLevel (q d b E W m r₀ v : PTm n) : PTm n :=
  twistPrecisionLevel q d b E W m r₀+(binaryLength (pw E W*E)+(v+v))

section Levels

variable (q d b E W m r₀ v : PTm n)

theorem level_twisted :
    Γ ⊢[PRAAx] le (twistPrecisionLevel q d b E W m r₀) (decayPrecisionLevel q d b E W m r₀ v) :=
  le_add_right _ _

theorem level_observation :
    Γ ⊢[PRAAx] le (binaryLength (pw E W*E)) (decayPrecisionLevel q d b E W m r₀ v) :=
  le_trans (le_add_right _ _) (le_add_left _ _)

theorem level_grid : Γ ⊢[PRAAx] le (v+v) (decayPrecisionLevel q d b E W m r₀ v) :=
  le_trans (le_add_left _ _) (le_add_left _ _)

end Levels

/-! ### The quadrature hypotheses from the clocks -/

/-- **`ready` from the point conditions and the clocks.** The panel condition holds at the zero offset, the
radius condition `R + 1 ≤ 2^v` is paid by the grid level, and `2v ≤ p` by the precision. -/
theorem ready_of_point_later (g : Grid) (pM zM BM : PTm 1) (R E W N l x : PTm n)
    (hE : Γ ⊢[PRAAx] le one E) (hN : Γ ⊢[PRAAx] le one N)
    (hpoint : Γ ⊢[PRAAx] separated (scalarAt zM x) (scalarAt BM x) ⋏
      separated (shifted (scalarAt zM x) (scalarAt BM x)) (scalarAt BM x) ⋏
      GaussianEulerExponentCompactBounds.source (shifted (scalarAt zM x) (scalarAt BM x)) R (scalarAt BM x) one ⋏
      GaussianEulerExponentCompactBounds.source (shifted (shifted (scalarAt zM x) (scalarAt BM x)) (scalarAt BM x))
        R (scalarAt BM x) one)
    (zeroOffset : Γ ⊢[PRAAx] scalarAt g.offset x ≐ zero)
    (hv : Γ ⊢[PRAAx] le (gridLevel E N l (quadratureCost R (scalarAt BM x) (pw E W)))
      (scalarAt g.gridClock x))
    (hp : Γ ⊢[PRAAx] le (scalarAt g.gridClock x+scalarAt g.gridClock x) (scalarAt pM x)) :
    Γ ⊢[PRAAx] ready g pM zM BM R (pw E W) (panels g (pw E W) x) x := by
  let T := pw E W
  let C := quadratureCost R (scalarAt BM x) T
  refine .andI hpoint.andE₁ (.andI hpoint.andE₂.andE₁ (.andI hpoint.andE₂.andE₂.andE₁ (.andI hpoint.andE₂.andE₂.andE₂
    (.andI (le_congr ((congrAdd (mesh_starts_at_one g x zeroOffset) (.eqRefl _)).eqTrans
        (mesh_ends_at_cutoff g T x (pw_one_le hE W))).eqSymm (.eqRefl _) (le_refl _)) (.andI ?_ hp)))))
  have hN4 : Γ ⊢[PRAAx] le one (N*(two*(l+num 4))) := by ipra_pos [hN]
  refine le_trans (le_add_left (R+one) _ : Γ ⊢[PRAAx] le (R+one) C)
    (le_trans (le_congr ((congrMul (.eqRefl one) (one_mul C)).eqTrans (one_mul C)) (.eqRefl _)
        (Common.mul_le_mul hE (Common.mul_le_mul hN4 (le_refl C))))
      (le_trans (binary_length_correct _).andE₁ (unit_monotone hv)))

/-- **`ready` from the point conditions and the clocks.** The panel condition holds at the zero offset, the
radius condition `R + 1 ≤ 2^v` is paid by the grid level, and `2v ≤ p` by the precision. -/
theorem ready_of_point (g : Grid) (pM zM BM : PTm 1) (R E W N l x : PTm n)
    (hE : Γ ⊢[PRAAx] le one E) (hN : Γ ⊢[PRAAx] le one N)
    (hpoint : Γ ⊢[PRAAx] separated (scalarAt zM x) (scalarAt BM x) ⋏
      separated (shifted (scalarAt zM x) (scalarAt BM x)) (scalarAt BM x) ⋏
      GaussianEulerExponentCompactBounds.source (shifted (scalarAt zM x) (scalarAt BM x)) R (scalarAt BM x) one ⋏
      GaussianEulerExponentCompactBounds.source (shifted (shifted (scalarAt zM x) (scalarAt BM x)) (scalarAt BM x))
        R (scalarAt BM x) one)
    (zeroOffset : Γ ⊢[PRAAx] scalarAt g.offset x ≐ zero)
    (hv : Γ ⊢[PRAAx] scalarAt g.gridClock x ≐
      gridLevel E N l (quadratureCost R (scalarAt BM x) (pw E W)))
    (hp : Γ ⊢[PRAAx] le (scalarAt g.gridClock x+scalarAt g.gridClock x) (scalarAt pM x)) :
    Γ ⊢[PRAAx] ready g pM zM BM R (pw E W) (panels g (pw E W) x) x :=
  ready_of_point_later g pM zM BM R E W N l x hE hN hpoint zeroOffset
    (le_congr hv (.eqRefl _) (le_refl _)) hp

#print axioms ready_of_point_later
#print axioms ready_of_point

/-! ### The combined statement -/

/-- **The twisted Mellin quadrature against the logarithmic derivatives right of one and the principal name,
within `2^{-m}`, with decaying endpoints.** -/
theorem mellin_against_twisted_decay_small (g : Grid) (pM zM BM : PTm 1)
    (r r₀ s₀ q d J a b H j R E W l x m : PTm n)
    -- the point, the level and the twist
    (hq : Γ ⊢[PRAAx] le one q) (hd : Γ ⊢[PRAAx] Primes.prime d)
    (ho : Γ ⊢[PRAAx] par d ≐ one) (hc : Γ ⊢[PRAAx] gcd q d ≐ one)
    (hb : Γ ⊢[PRAAx] le one b)
    (ha : Γ ⊢[PRAAx] lt b a) (h3 : Γ ⊢[PRAAx] le a (num 3*b))
    (hj : Γ ⊢[PRAAx] le j (two*(b*H))) (hH : Γ ⊢[PRAAx] le H (J+num 8))
    -- the parameter choices
    (hEd : Γ ⊢[PRAAx] le ((succ (count q)*((two*(l+num 4))*((num 12)*(b*b))+one))*unit (succ m+two)) E)
    (hEt : Γ ⊢[PRAAx] le (unit (two*twistTailLevel q b (succ m))) E)
    (hWb : Γ ⊢[PRAAx] le b W)
    (hr₀ : Γ ⊢[PRAAx] le (binaryLength (b*b*(b*b))+succ m) r₀)
    (hrs : Γ ⊢[PRAAx] le r₀ s₀)
    (hr : Γ ⊢[PRAAx] le (decayPrecisionLevel q d b E W (succ m) r₀
      (gridLevel E (scalarAt g.source.cutoff x) l (quadratureCost R (scalarAt BM x) (pw E W)))) r)
    -- the Mellin quadrature
    (hR : Γ ⊢[PRAAx] le one R)
    (hpoint : Γ ⊢[PRAAx] separated (scalarAt zM x) (scalarAt BM x) ⋏
      separated (shifted (scalarAt zM x) (scalarAt BM x)) (scalarAt BM x) ⋏
      GaussianEulerExponentCompactBounds.source (shifted (scalarAt zM x) (scalarAt BM x)) R (scalarAt BM x) one ⋏
      GaussianEulerExponentCompactBounds.source (shifted (shifted (scalarAt zM x) (scalarAt BM x)) (scalarAt BM x))
        R (scalarAt BM x) one)
    (zeroOffset : Γ ⊢[PRAAx] scalarAt g.offset x ≐ zero)
    (cover : Γ ⊢[PRAAx] covers g (panels g (pw E W) x) x)
    (hv : Γ ⊢[PRAAx] scalarAt g.gridClock x ≐
      gridLevel E (scalarAt g.source.cutoff x) l (quadratureCost R (scalarAt BM x) (pw E W)))
    -- matching the Mellin data with the point and the source
    (hP : Γ ⊢[PRAAx] scalarAt pM x ≐ headPrecision r b)
    (hZ : Γ ⊢[PRAAx] scalarAt zM x ≐ mellinPoint a b j (b*H) b)
    (hB : Γ ⊢[PRAAx] scalarAt BM x ≐ b*b)
    (twist : Γ ⊢[PRAAx] scalarAt g.source.twist x ≐ d)
    (modulus : Γ ⊢[PRAAx] scalarAt g.source.modulus x ≐ q)
    (mesh : Γ ⊢[PRAAx] scalarAt g.source.mesh x ≐ GammaEulerConstantName.mesh (headPrecision r b))
    (hCheb : Γ ⊢[PRAAx] le (GammaEulerConstantName.mesh (headPrecision r b)*
      pw two (two*(two*scalarAt g.source.cutoff x))) (scalarAt g.source.horizon x))
    (hT : Γ ⊢[PRAAx] le (pw E W) (scalarAt g.source.cutoff x))
    (hl : Γ ⊢[PRAAx] le (scalarAt g.source.cutoff x) (pw two l)) :
    let k := twistStage r q d J b
    let I := atomFactor (mellinPoint a b j (b*H) b) (b*b)
    let z := centeredVertex J b H a j
    Γ ⊢[PRAAx] distanceBounded
      (qmul (StandardGaussianFiniteFolds.naturalPoint (succ (count q)))
        (sum (nodeBody g pM zM BM) (panels g (pw E W) x) x))
      (qmul I (qsub (qadd (characterSum q J k z) (principalName q a b j H s₀)) (twistedCharacterSum q d J k z)))
      one (unit m) := by
  intro k I z
  let p := headPrecision r b
  let t := twistTailLevel q b (succ m)
  let s' := twistColumnLevel q r b (succ m)
  let N := scalarAt g.source.cutoff x
  let Hz := scalarAt g.source.horizon x
  let Sm := sourceMass g.source x
  let B := scalarAt BM x
  let T := pw E W
  let v := gridLevel E N l (quadratureCost R B T)
  have hpr : Γ ⊢[PRAAx] le r p := head_precision_later r b
  have hrt : Γ ⊢[PRAAx] le (twistPrecisionLevel q d b E W (succ m) r₀) r :=
    le_trans (level_twisted q d b E W (succ m) r₀ v) hr
  have lTw := le_trans (level_twist q d b E W (succ m) r₀) hrt
  -- the derived hypotheses of `mellin_against_twisted_decay`
  have hE : Γ ⊢[PRAAx] le one E := le_trans (unit_positive _) hEt
  have hW : Γ ⊢[PRAAx] le one W := le_trans hb hWb
  have paid : Γ ⊢[PRAAx] le (T*E) (unit (scalarAt pM x)) := by
    ipra_rw [hP]
    exact le_trans (binary_length_correct _).andE₁
      (unit_monotone (by ipra_le! with [level_observation q d b E W (succ m) r₀ v, hr, hpr]))
  have hN : Γ ⊢[PRAAx] le one N := le_trans (pw_one_le hE W) hT
  have hM : Γ ⊢[PRAAx] le one (scalarAt g.source.mesh x) := le_congr (.eqRefl _) mesh.eqSymm (by ipra_metric_pos)
  have hN4 : Γ ⊢[PRAAx] le N (pw two (two*(two*N))) := le_trans (le_succ_self N)
    (le_trans (RationalClosure.succ_le_two_pow N) (unit_monotone (by ipra_le!)))
  have hCheb' : Γ ⊢[PRAAx] le (scalarAt g.source.mesh x*pw two (two*(two*N))) Hz :=
    le_congr (congrMul mesh.eqSymm (.eqRefl _)) (.eqRefl _) hCheb
  have hL : Γ ⊢[PRAAx] le (scalarAt g.source.mesh x*N) Hz := le_trans (mul_le_mul_left _ hN4) hCheb'
  -- the clocks of the grid
  have main := mellin_against_twisted_decay g pM zM BM r r₀ s₀ q d J k a b H j s' R E W Sm x t
    hq hd ho hc hb ha h3 hj hH (le_add_right _ _) (le_add_left _ _)
    (twist_phase_fits q d r b (succ m) hb lTw)
    (relative_column_fits q d r b (succ m) hb lTw (le_trans (level_relative q d b E W (succ m) r₀) hrt))
    hrs (principal_cutoff r r₀ b hb (le_trans (level_moment_cutoff q d b E W (succ m) r₀) hrt))
    (principal_clock r r₀ b (le_trans (level_moment_clock q d b E W (succ m) r₀) hrt)) hE hW hR paid zeroOffset
    (ready_of_point g pM zM BM R E W N l x hE hN hpoint zeroOffset hv (by
      ipra_rw [hv, hP]
      ipra_le! with [level_grid q d b E W (succ m) r₀ v, hr, hpr]))
    cover (le_trans (mul_le_mul_left E (mul_le_mul_left _ (le_add_right _ _)))
      (grid_paid_of_level g l E (quadratureCost R B T) x hN hM hL hCheb' hl (le_congr (.eqRefl _) hv.eqSymm (le_refl _))))
    hP hZ hB hWb twist modulus mesh (le_trans (mul_le_mul_left (GammaEulerConstantName.mesh p) (le_trans hT hN4)) hCheb) hT
    (power_cutoff_large E W b t hWb hEt) (head_cutoff_large r b t hb (le_trans (level_tail q d b E W (succ m) r₀) hrt))
  -- the four errors of the chain, at `m + 1`
  refine distance_radius_mono _ _ _ _ _ _ ?_ (unit_positive m) (combine_small (chain_small (succ m) _ _ _ _ _ _ _ _
    (decay_error_small_cutoff g BM l Sm (succ (count q)) (succ m+two) E x hN hM hL hCheb' hl (le_refl _) (by
      ipra_rw [hB]
      exact hEd))
    (twist_bridge_small q a b j H T (succ m) p hb h3 (le_trans (le_trans (level_bridge q d b E W (succ m) r₀) hrt) hpr))
    (pays _ _) (twist_class_small q b r (succ m) (le_trans (level_column q d b E W (succ m) r₀) hrt)))
    (principal_small b (succ m) r₀ hr₀)) main
  dsimp only [Sm, p]
  unfold chainDen
  ipra_metric_pos with [source_mass_positive (Γ := Γ) g.source x]

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.DecayScheduleSmall
