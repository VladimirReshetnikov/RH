import IPRADerivations.AnalyticNumberTheory.GRH.Completion.DecayScheduleFeasible
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.WideRightCost
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.WideRightChain

/-!
# The twisted Mellin identity against the Dirichlet names within `2^{-m}`, on a wide strip

`DecayScheduleSmall.mellin_against_twisted_decay_small` and
`DecayScheduleFeasible.mellin_against_twisted_decay_scheduled` schedule the chain of
`DecayScheduleChain` for `b < a ≤ 3b`. The bound `a ≤ 3b` enters there twice: in the Taylor
tables of the right-hand side, and in the bridge error, paid by `twistBridgeCap` through
`MellinCostRow.rowBound`. This module schedules the chain of `WideRightChain` (Dirichlet names on
the right-hand side, no chart) for `b < a ≤ σ·b`, `σ` an arbitrary program (written `S` in the
code), with the bridge error paid by `WideRightCost.twistBridgeCapW σ`:

* `widePrecisionLevel σ q d b E W m r₀ v = decayPrecisionLevel q d b E W m r₀ v + bl(twistBridgeCapW σ q b E^W) + m + 2`.
* `mellin_against_names_wide_small`: for any `r ≥ widePrecisionLevel σ q d b E W (m+1) r₀ v` (`v` the
  grid level), `r₀ ≥ bl(b⁴) + m + 1`, `s₀ ≥ r₀`, `E` above the decayed lower bounds `hEd`, `hEt`,

      dist((count q + 1)·Q_d, I·(Σ_{o<count q} N_o(s) + principalName − Σ_{o ≤ count q} N^{(d)}_{e_o}(s))) ≤ 2^{-m},

  `N_o`, `N^{(d)}_{e_o}` the Dirichlet names of `WideRightNames` at precision `nameClock r b`.
* `mellin_against_names_wide_scheduled`: the same with `E = decayCutoff q b W m`, `N = E^W`,
  `l = decayLog q b W m`, `r₀ = s₀ = bl(b⁴) + m + 1` and `r = widePrecisionLevel` at the grid clock.

All schedule lemmas of `TwistScheduleErrors`, `TwistScheduleSmall`, `DecayScheduleSmall`,
`DecayScheduleFeasible` are reused unchanged; only the bridge level is new.

Not proved here (explicit hypotheses, as in `mellin_against_twisted_decay_small` with `h3`
replaced by `hσ : a ≤ σ·b` and without `hj`, `hH`): the point and twist conditions (`hq`, `hd`, `ho`,
`hc`, `hb`, `ha`, `hσ`, `hWb`), the four point conditions `hpoint` and `hR`, the zero offset and the
covering of the panels, the matching of the Mellin data (`hP`, `hZ`, `hB`, `twist`, `modulus`,
`mesh`), the horizon `hCheb`, the grid clock `hv`, and in `_small` the cutoff conditions `hT`, `hl`,
the precisions `hr₀`, `hrs`, `hr` and the lower bounds `hEd`, `hEt`.
-/

set_option autoImplicit false
set_option maxHeartbeats 2400000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.WideRightSchedule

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
open GeneratedExponentTables (count)
open DecayScheduleFeasible (decayCutoff decayLog cutoff_power decay_cutoff_large decay_cutoff_tail)
open DecayScheduleHarmonic (gridLevel grid_paid_of_level decay_error_small_cutoff)
open DecayScheduleSmall (quadratureCost decayPrecisionLevel level_twisted level_observation level_grid
  ready_of_point_later)
open MellinBridgePower (mellinPoint atomFactor)
open MellinCostSchedule (pays head_precision_later head_cutoff_large power_cutoff_large)
open MellinCostSmall (chain_small)
open MellinTwistPrincipal (principalName)
open MellinTwistQuadrature (twistTailError)
open PrimeRemainderDyadicLaplaceQuadrature (Grid)
open PrimeRemainderMellinDirichletPrefix (panels)
open PrimeRemainderMellinPrimeRows (sourceMass source_mass_positive)
open PrimeRemainderMellinPrimeTranspose (covers nodeBody)
open SignedGammaWindowSelection.Grid (scalarAt)
open StageOneOverlapClassSum (headPrecision nameClock)
open TwistScheduleErrors (twistColumnLevel twist_phase_fits relative_column_fits twist_class_small
  principal_cutoff principal_clock principal_small)
open TwistScheduleSmall (twistTailLevel twistPrecisionLevel level_column level_tail
  level_twist level_relative level_moment_cutoff level_moment_clock combine_small)
open WideRightChain (mellin_against_names_decay_at_gap)
open WideRightCost (twistBridgeCapW twist_bridge_small_wide)
open WideRightNames (characterNames twistedNames)

variable {n : ℕ} {Γ : List (Fm PTm n)}

/-! ### The precision level -/

/-- The lower bound of the requested precision on the wide strip `a ≤ S·b`: the decayed level plus the
bridge level at the wide cap. -/
def widePrecisionLevel (S q d b E W m r₀ v : PTm n) : PTm n :=
  decayPrecisionLevel q d b E W m r₀ v+(binaryLength (twistBridgeCapW S q b (pw E W))+(m+two))

theorem level_decay (S q d b E W m r₀ v : PTm n) :
    Γ ⊢[PRAAx] le (decayPrecisionLevel q d b E W m r₀ v) (widePrecisionLevel S q d b E W m r₀ v) :=
  le_add_right _ _

theorem level_wide_bridge (S q d b E W m r₀ v : PTm n) :
    Γ ⊢[PRAAx] le (binaryLength (twistBridgeCapW S q b (pw E W))+(m+two)) (widePrecisionLevel S q d b E W m r₀ v) :=
  le_add_left _ _

/-! ### The identity within `2^{-m}` -/

/-- Pay the residue tail and the Mellin decay at any certified rate `V ≤ b`.
The mesh denominator stays in the error constants but drops out of the exponent. -/
theorem mellin_against_names_wide_on_finer_grid (g : Grid) (pM zM BM : PTm 1)
    (S r r₀ s₀ q d a b H j R E W l x m V : PTm n)
    -- the point, the level and the twist
    (hq : Γ ⊢[PRAAx] le one q) (hd : Γ ⊢[PRAAx] Primes.prime d)
    (ho : Γ ⊢[PRAAx] par d ≐ one) (hc : Γ ⊢[PRAAx] gcd q d ≐ one)
    (hb : Γ ⊢[PRAAx] le one b)
    (ha : Γ ⊢[PRAAx] lt b a) (hσ : Γ ⊢[PRAAx] le a (S*b))
    -- the parameter choices
    (hEd : Γ ⊢[PRAAx] le ((succ (count q)*((two*(l+num 4))*((num 12)*(b*b))+one))*unit (succ m+two)) E)
    (hEt : Γ ⊢[PRAAx] le (unit (two*twistTailLevel q b (succ m))) E)
    (hV : Γ ⊢[PRAAx] le one V) (hVb : Γ ⊢[PRAAx] le V b)
    (hgap : Γ ⊢[PRAAx] RawCharacterDyadicRate.gap V a b) (hVW : Γ ⊢[PRAAx] le V W)
    (hr₀ : Γ ⊢[PRAAx] le (binaryLength (b*b*(b*b))+succ m) r₀)
    (hrs : Γ ⊢[PRAAx] le r₀ s₀)
    (hr : Γ ⊢[PRAAx] le (widePrecisionLevel S q d b E W (succ m) r₀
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
    (hv : Γ ⊢[PRAAx] le (gridLevel E (scalarAt g.source.cutoff x) l (quadratureCost R (scalarAt BM x) (pw E W)))
      (scalarAt g.gridClock x))
    (hv₂ : Γ ⊢[PRAAx] le (scalarAt g.gridClock x+scalarAt g.gridClock x) r)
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
    let s := nameClock r b
    let I := atomFactor (mellinPoint a b j (b*H) b) (b*b)
    Γ ⊢[PRAAx] distanceBounded
      (qmul (StandardGaussianFiniteFolds.naturalPoint (succ (count q)))
        (sum (nodeBody g pM zM BM) (panels g (pw E W) x) x))
      (qmul I (qsub (qadd (characterNames q d s a b j (b*H)) (principalName q a b j H s₀))
        (twistedNames q d s a b j (b*H))))
      one (unit m) := by
  intro s I
  let p := headPrecision r b; let t := twistTailLevel q b (succ m); let s' := twistColumnLevel q r b (succ m)
  let N := scalarAt g.source.cutoff x; let Mh := GammaEulerConstantName.mesh p
  let Hz := scalarAt g.source.horizon x; let Sm := sourceMass g.source x
  let B := scalarAt BM x; let T := pw E W; let v := gridLevel E N l (quadratureCost R B T)
  have hpr : Γ ⊢[PRAAx] le r p := head_precision_later r b
  have hrd : Γ ⊢[PRAAx] le (decayPrecisionLevel q d b E W (succ m) r₀ v) r :=
    le_trans (level_decay S q d b E W (succ m) r₀ v) hr
  have hrt : Γ ⊢[PRAAx] le (twistPrecisionLevel q d b E W (succ m) r₀) r :=
    le_trans (level_twisted q d b E W (succ m) r₀ v) hrd
  have lTw := le_trans (level_twist q d b E W (succ m) r₀) hrt
  -- the derived hypotheses of `mellin_against_names_decay`
  have hE : Γ ⊢[PRAAx] le one E := le_trans (unit_positive _) hEt
  have hN : Γ ⊢[PRAAx] le one N := le_trans (pw_one_le hE W) hT
  have hM : Γ ⊢[PRAAx] le one (scalarAt g.source.mesh x) :=
    le_congr (.eqRefl _) mesh.eqSymm (by unfold GammaEulerConstantName.mesh; ipra_pos [unit_positive p])
  have hN4 : Γ ⊢[PRAAx] le N (pw two (two*(two*N))) :=
    le_trans (le_succ_self N) (le_trans (RationalClosure.succ_le_two_pow N)
      (unit_monotone (show Γ ⊢[PRAAx] le N (two*(two*N)) by ipra_le!)))
  have hCheb' : Γ ⊢[PRAAx] le (scalarAt g.source.mesh x*pw two (two*(two*N))) Hz :=
    le_congr (congrMul mesh.eqSymm (.eqRefl _)) (.eqRefl _) hCheb
  have hL : Γ ⊢[PRAAx] le (scalarAt g.source.mesh x*N) Hz := le_trans (mul_le_mul_left _ hN4) hCheb'
  -- the clocks of the grid
  have main := mellin_against_names_decay_at_gap g pM zM BM r r₀ s₀ q d a b H j s' R E W Sm x t V hq hd ho hc hb ha
    (twist_phase_fits q d r b (succ m) hb lTw)
    (relative_column_fits q d r b (succ m) hb lTw (le_trans (level_relative q d b E W (succ m) r₀) hrt))
    hrs
    (principal_cutoff r r₀ b hb (le_trans (level_moment_cutoff q d b E W (succ m) r₀) hrt))
    (principal_clock r r₀ b (le_trans (level_moment_clock q d b E W (succ m) r₀) hrt))
    hE (le_trans hV hVW) hR
    (le_congr (.eqRefl _) (congrAp2 powF hP.eqSymm (.eqRefl two))
      (le_trans (binary_length_correct (T*E)).andE₁
        (unit_monotone (le_trans (le_trans (level_observation q d b E W (succ m) r₀ v) hrd) hpr))))
    zeroOffset
    (ready_of_point_later g pM zM BM R E W N l x hE hN hpoint zeroOffset hv
      (le_congr (.eqRefl _) hP.eqSymm (le_trans hv₂ hpr)))
    cover
    (le_trans (mul_le_mul_left E (mul_le_mul_left _ (le_add_right _ _)))
      (grid_paid_of_level g l E (quadratureCost R B T) x hN hM hL hCheb' hl hv))
    hP hZ hB hV hVb hgap hVW twist modulus mesh (le_trans (mul_le_mul_left Mh (le_trans hT hN4)) hCheb) hT
    (power_cutoff_large E W V t hVW hEt)
    (head_cutoff_large r b t hb (le_trans (level_tail q d b E W (succ m) r₀) hrt))
  -- the four errors of the chain, at `m + 1`
  exact distance_radius_mono _ _ _ _ _ _
    (by ipra_pos [source_mass_positive _ x, hE, unit_positive p, unit_positive t, unit_positive s', unit_positive r, unit_positive r₀])
    (unit_positive m)
    (combine_small
      (chain_small (succ m) _ _ _ _ _ _ _ _
        (decay_error_small_cutoff g BM l Sm (succ (count q)) (succ m+two) E x hN hM hL hCheb' hl (le_refl _)
          (by ipra_le! with [hEd, hB]))
        (twist_bridge_small_wide S q a b j H T (succ m) p hb hσ
          (le_trans (le_trans (level_wide_bridge S q d b E W (succ m) r₀ v) hr) hpr))
        (pays (twistTailError q b) (succ m+two))
        (twist_class_small q b r (succ m) (le_trans (level_column q d b E W (succ m) r₀) hrt)))
      (principal_small b (succ m) r₀ hr₀))
    main

/-- Pay the residue tail and the Mellin decay at any certified rate `V ≤ b`.
The mesh denominator stays in the error constants but drops out of the exponent. -/
theorem mellin_against_names_wide_small_at_gap (g : Grid) (pM zM BM : PTm 1)
    (S r r₀ s₀ q d a b H j R E W l x m V : PTm n)
    -- the point, the level and the twist
    (hq : Γ ⊢[PRAAx] le one q) (hd : Γ ⊢[PRAAx] Primes.prime d)
    (ho : Γ ⊢[PRAAx] par d ≐ one) (hc : Γ ⊢[PRAAx] gcd q d ≐ one)
    (hb : Γ ⊢[PRAAx] le one b)
    (ha : Γ ⊢[PRAAx] lt b a) (hσ : Γ ⊢[PRAAx] le a (S*b))
    -- the parameter choices
    (hEd : Γ ⊢[PRAAx] le ((succ (count q)*((two*(l+num 4))*((num 12)*(b*b))+one))*unit (succ m+two)) E)
    (hEt : Γ ⊢[PRAAx] le (unit (two*twistTailLevel q b (succ m))) E)
    (hV : Γ ⊢[PRAAx] le one V) (hVb : Γ ⊢[PRAAx] le V b)
    (hgap : Γ ⊢[PRAAx] RawCharacterDyadicRate.gap V a b) (hVW : Γ ⊢[PRAAx] le V W)
    (hr₀ : Γ ⊢[PRAAx] le (binaryLength (b*b*(b*b))+succ m) r₀)
    (hrs : Γ ⊢[PRAAx] le r₀ s₀)
    (hr : Γ ⊢[PRAAx] le (widePrecisionLevel S q d b E W (succ m) r₀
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
    let s := nameClock r b
    let I := atomFactor (mellinPoint a b j (b*H) b) (b*b)
    Γ ⊢[PRAAx] distanceBounded
      (qmul (StandardGaussianFiniteFolds.naturalPoint (succ (count q)))
        (sum (nodeBody g pM zM BM) (panels g (pw E W) x) x))
      (qmul I (qsub (qadd (characterNames q d s a b j (b*H)) (principalName q a b j H s₀))
        (twistedNames q d s a b j (b*H))))
      one (unit m) :=
  mellin_against_names_wide_on_finer_grid g pM zM BM S r r₀ s₀ q d a b H j R E W l x m V
    hq hd ho hc hb ha hσ hEd hEt hV hVb hgap hVW hr₀ hrs hr hR hpoint zeroOffset cover
    (le_congr hv (.eqRefl _) (le_refl _))
    (le_congr (congrAdd hv hv).eqSymm (.eqRefl _) (le_trans (level_grid _ _ _ _ _ _ _ _)
      (le_trans (level_decay _ _ _ _ _ _ _ _ _) hr)))
    hP hZ hB twist modulus mesh hCheb hT hl

#print axioms mellin_against_names_wide_on_finer_grid

/-- **The twisted Mellin quadrature against the Dirichlet names and the principal name, within
`2^{-m}`, on the strip `1 < Re s ≤ S`.** -/
theorem mellin_against_names_wide_small (g : Grid) (pM zM BM : PTm 1)
    (S r r₀ s₀ q d a b H j R E W l x m : PTm n)
    -- the point, the level and the twist
    (hq : Γ ⊢[PRAAx] le one q) (hd : Γ ⊢[PRAAx] Primes.prime d)
    (ho : Γ ⊢[PRAAx] par d ≐ one) (hc : Γ ⊢[PRAAx] gcd q d ≐ one)
    (hb : Γ ⊢[PRAAx] le one b)
    (ha : Γ ⊢[PRAAx] lt b a) (hσ : Γ ⊢[PRAAx] le a (S*b))
    -- the parameter choices
    (hEd : Γ ⊢[PRAAx] le ((succ (count q)*((two*(l+num 4))*((num 12)*(b*b))+one))*unit (succ m+two)) E)
    (hEt : Γ ⊢[PRAAx] le (unit (two*twistTailLevel q b (succ m))) E)
    (hWb : Γ ⊢[PRAAx] le b W)
    (hr₀ : Γ ⊢[PRAAx] le (binaryLength (b*b*(b*b))+succ m) r₀)
    (hrs : Γ ⊢[PRAAx] le r₀ s₀)
    (hr : Γ ⊢[PRAAx] le (widePrecisionLevel S q d b E W (succ m) r₀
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
    let s := nameClock r b
    let I := atomFactor (mellinPoint a b j (b*H) b) (b*b)
    Γ ⊢[PRAAx] distanceBounded
      (qmul (StandardGaussianFiniteFolds.naturalPoint (succ (count q)))
        (sum (nodeBody g pM zM BM) (panels g (pw E W) x) x))
      (qmul I (qsub (qadd (characterNames q d s a b j (b*H)) (principalName q a b j H s₀))
        (twistedNames q d s a b j (b*H))))
      one (unit m) :=
  mellin_against_names_wide_small_at_gap g pM zM BM S r r₀ s₀ q d a b H j R E W l x m b
    hq hd ho hc hb ha hσ hEd hEt hb (le_refl _) (MellinTwistTail.denominator_gap ha) hWb
    hr₀ hrs hr hR hpoint zeroOffset cover hv hP hZ hB twist modulus mesh hCheb hT hl

#print axioms mellin_against_names_wide_small_at_gap
#print axioms mellin_against_names_wide_small

/-! ### The scheduled identity -/

/-- **The wide twisted identity on an explicit schedule.** The cutoff base is `E = decayCutoff q b W m`,
the source cutoff is `E^W`, and the requested precision is the wide level at the grid clock. -/
theorem mellin_against_names_wide_scheduled (g : Grid) (pM zM BM : PTm 1)
    (S q d a b H j R W x m : PTm n)
    -- the point, the level and the twist
    (hq : Γ ⊢[PRAAx] le one q) (hd : Γ ⊢[PRAAx] Primes.prime d)
    (ho : Γ ⊢[PRAAx] par d ≐ one) (hc : Γ ⊢[PRAAx] gcd q d ≐ one)
    (hb : Γ ⊢[PRAAx] le one b)
    (ha : Γ ⊢[PRAAx] lt b a) (hσ : Γ ⊢[PRAAx] le a (S*b))
    (hWb : Γ ⊢[PRAAx] le b W)
    -- the Mellin quadrature
    (hR : Γ ⊢[PRAAx] le one R)
    (hpoint : Γ ⊢[PRAAx] separated (scalarAt zM x) (scalarAt BM x) ⋏
      separated (shifted (scalarAt zM x) (scalarAt BM x)) (scalarAt BM x) ⋏
      GaussianEulerExponentCompactBounds.source (shifted (scalarAt zM x) (scalarAt BM x)) R (scalarAt BM x) one ⋏
      GaussianEulerExponentCompactBounds.source (shifted (shifted (scalarAt zM x) (scalarAt BM x)) (scalarAt BM x))
        R (scalarAt BM x) one)
    (zeroOffset : Γ ⊢[PRAAx] scalarAt g.offset x ≐ zero)
    (cover : Γ ⊢[PRAAx] covers g (panels g (pw (decayCutoff q b W m) W) x) x)
    (hv : Γ ⊢[PRAAx] scalarAt g.gridClock x ≐ gridLevel (decayCutoff q b W m) (scalarAt g.source.cutoff x)
      (decayLog q b W m) (quadratureCost R (scalarAt BM x) (pw (decayCutoff q b W m) W)))
    -- matching the Mellin data with the point and the source
    (hP : Γ ⊢[PRAAx] scalarAt pM x ≐ headPrecision (widePrecisionLevel S q d b (decayCutoff q b W m) W (succ m)
      (binaryLength (b*b*(b*b))+succ m) (scalarAt g.gridClock x)) b)
    (hZ : Γ ⊢[PRAAx] scalarAt zM x ≐ mellinPoint a b j (b*H) b)
    (hB : Γ ⊢[PRAAx] scalarAt BM x ≐ b*b)
    (twist : Γ ⊢[PRAAx] scalarAt g.source.twist x ≐ d)
    (modulus : Γ ⊢[PRAAx] scalarAt g.source.modulus x ≐ q)
    (mesh : Γ ⊢[PRAAx] scalarAt g.source.mesh x ≐ GammaEulerConstantName.mesh (headPrecision
      (widePrecisionLevel S q d b (decayCutoff q b W m) W (succ m) (binaryLength (b*b*(b*b))+succ m)
        (scalarAt g.gridClock x)) b))
    (hCheb : Γ ⊢[PRAAx] le (GammaEulerConstantName.mesh (headPrecision
      (widePrecisionLevel S q d b (decayCutoff q b W m) W (succ m) (binaryLength (b*b*(b*b))+succ m)
        (scalarAt g.gridClock x)) b)*pw two (two*(two*scalarAt g.source.cutoff x))) (scalarAt g.source.horizon x))
    (cutoff : Γ ⊢[PRAAx] scalarAt g.source.cutoff x ≐ pw (decayCutoff q b W m) W) :
    let E := decayCutoff q b W m
    let r₀ := binaryLength (b*b*(b*b))+succ m
    let r := widePrecisionLevel S q d b E W (succ m) r₀ (scalarAt g.gridClock x)
    let s := nameClock r b
    let I := atomFactor (mellinPoint a b j (b*H) b) (b*b)
    Γ ⊢[PRAAx] distanceBounded
      (qmul (StandardGaussianFiniteFolds.naturalPoint (succ (count q)))
        (sum (nodeBody g pM zM BM) (panels g (pw E W) x) x))
      (qmul I (qsub (qadd (characterNames q d s a b j (b*H)) (principalName q a b j H r₀))
        (twistedNames q d s a b j (b*H))))
      one (unit m) := by
  intro E r₀ r s I
  let l := decayLog q b W m
  exact mellin_against_names_wide_small g pM zM BM S r r₀ r₀ q d a b H j R E W l x m hq hd ho hc hb ha hσ
    (decay_cutoff_large q b W m) (decay_cutoff_tail q b W m) hWb (le_refl _) (le_refl _)
    (by dsimp only [r, E, l, widePrecisionLevel, decayPrecisionLevel]; ipra_le! with [hv])
    hR hpoint zeroOffset cover hv hP hZ hB twist modulus mesh hCheb
    (by dsimp only [E]; ipra_le! with [cutoff]) (by dsimp only [E, l]; ipra_le! with [cutoff, cutoff_power q b W m])

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.WideRightSchedule
