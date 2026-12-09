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
open GaussianRationalHorner (qmul qadd positive_product)
open GaussianRationalMetric (distanceBounded qsub)
open GaussianRationalDistanceOrder (distance_radius_mono)
open GaussianRationalFiniteSum (sum)
open GaussianRootSchedule (binaryLength binary_length_correct)
open GaussianDyadicRowTail (cutoff)
open GeneratedExponentTables (count)
open DecayScheduleFeasible (decayCutoff decayLog cutoff_power decay_cutoff_large decay_cutoff_tail)
open DecayScheduleHarmonic (gridLevel grid_paid_of_level decay_error_small_cutoff)
open DecayScheduleSmall (quadratureCost decayPrecisionLevel level_twisted level_observation level_grid
  ready_of_point)
open EndpointDecayQuadrature (decayError)
open MellinBridgeClassSum (chainNum chainDen)
open MellinBridgePower (mellinPoint atomFactor)
open MellinCostSchedule (pays head_precision_later head_cutoff_large power_cutoff_large)
open MellinCostSmall (chain_small)
open MellinTwistPrincipal (principalName)
open MellinTwistQuadrature (twistBridgeError twistTailError twistClassError)
open PrimeRemainderDyadicLaplaceQuadrature (Grid nodeDen)
open PrimeRemainderMellinActivePrimitive (primitiveCost)
open PrimeRemainderMellinCutoffKernel (cost)
open PrimeRemainderMellinDirichletPrefix (panels)
open PrimeRemainderMellinPrimePrimitive (ready mass)
open PrimeRemainderMellinPrimeRows (sourceMass source_mass_positive)
open PrimeRemainderMellinPrimeTranspose (covers nodeBody)
open SignedGammaWindowSelection.Grid (scalarAt)
open StageOneOverlapClassSum (headCutoff headPrecision nameClock)
open TwistScheduleErrors (twistColumnLevel twist_phase_fits relative_column_fits twist_class_small
  principal_cutoff principal_clock principal_small)
open TwistScheduleSmall (twistTailLevel twistPrecisionLevel level_column level_tail
  level_twist level_relative level_moment_cutoff level_moment_clock combine_small)
open WideRightChain (mellin_against_names_decay)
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
      one (unit m) := by
  intro s I
  let p := headPrecision r b
  let X := headCutoff r b
  let t := twistTailLevel q b (succ m)
  let s' := twistColumnLevel q r b (succ m)
  let N := scalarAt g.source.cutoff x
  let Mh := GammaEulerConstantName.mesh p
  let Hz := scalarAt g.source.horizon x
  let Sm := sourceMass g.source x
  let B := scalarAt BM x
  let T := pw E W
  let v := gridLevel E N l (quadratureCost R B T)
  have hpr : Γ ⊢[PRAAx] le r p := head_precision_later r b
  have hrd : Γ ⊢[PRAAx] le (decayPrecisionLevel q d b E W (succ m) r₀ v) r :=
    le_trans (level_decay S q d b E W (succ m) r₀ v) hr
  have hrt : Γ ⊢[PRAAx] le (twistPrecisionLevel q d b E W (succ m) r₀) r :=
    le_trans (level_twisted q d b E W (succ m) r₀ v) hrd
  have lB := le_trans (level_wide_bridge S q d b E W (succ m) r₀ v) hr
  have lC := le_trans (level_column q d b E W (succ m) r₀) hrt
  have lT : Γ ⊢[PRAAx] le t r := le_trans (level_tail q d b E W (succ m) r₀) hrt
  have lTw := le_trans (level_twist q d b E W (succ m) r₀) hrt
  have lRel := le_trans (level_relative q d b E W (succ m) r₀) hrt
  have lMc := le_trans (level_moment_cutoff q d b E W (succ m) r₀) hrt
  have lMk := le_trans (level_moment_clock q d b E W (succ m) r₀) hrt
  have lO : Γ ⊢[PRAAx] le (binaryLength (T*E)) r := le_trans (level_observation q d b E W (succ m) r₀ v) hrd
  have lG : Γ ⊢[PRAAx] le (v+v) r := le_trans (level_grid q d b E W (succ m) r₀ v) hrd
  -- the derived hypotheses of `mellin_against_names_decay`
  have hE : Γ ⊢[PRAAx] le one E := le_trans (unit_positive _) hEt
  have hW : Γ ⊢[PRAAx] le one W := le_trans hb hWb
  have hU : Γ ⊢[PRAAx] unit p ≐ unit (scalarAt pM x) := congrAp2 powF hP.eqSymm (.eqRefl two)
  have paid : Γ ⊢[PRAAx] le (T*E) (unit (scalarAt pM x)) :=
    le_congr (.eqRefl _) hU (le_trans (binary_length_correct _).andE₁ (unit_monotone (le_trans lO hpr)))
  have hN : Γ ⊢[PRAAx] le one N := le_trans (pw_one_le hE W) hT
  have hMh : Γ ⊢[PRAAx] le one Mh := positive_product _ _ (Common.one_le_succ (num 3)) (unit_positive p)
  have hM : Γ ⊢[PRAAx] le one (scalarAt g.source.mesh x) := le_congr (.eqRefl _) mesh.eqSymm hMh
  have h4N : Γ ⊢[PRAAx] le N (two*(two*N)) := by ipra_le!
  have hN4 : Γ ⊢[PRAAx] le N (pw two (two*(two*N))) :=
    le_trans (le_succ_self N) (le_trans (RationalClosure.succ_le_two_pow N) (unit_monotone h4N))
  have hCheb' : Γ ⊢[PRAAx] le (scalarAt g.source.mesh x*pw two (two*(two*N))) Hz :=
    le_congr (congrMul mesh.eqSymm (.eqRefl _)) (.eqRefl _) hCheb
  have hL : Γ ⊢[PRAAx] le (scalarAt g.source.mesh x*N) Hz := le_trans (mul_le_mul_left _ hN4) hCheb'
  have horizon : Γ ⊢[PRAAx] le (Mh*T) Hz :=
    le_trans (mul_le_mul_left Mh (le_trans hT hN4)) hCheb
  have htw := twist_phase_fits q d r b (succ m) hb lTw
  have hrel := relative_column_fits q d r b (succ m) hb lTw lRel
  have hXm := principal_cutoff r r₀ b hb lMc
  have hlm := principal_clock r r₀ b lMk
  have hTt : Γ ⊢[PRAAx] le (cutoff (RawCharacterFractionalLogWeight.stride one b) t) T :=
    power_cutoff_large E W b t hWb hEt
  have hXt : Γ ⊢[PRAAx] le (cutoff (RawCharacterFractionalLogWeight.stride one b) t) X :=
    head_cutoff_large r b t hb lT
  -- the clocks of the grid
  have hvp : Γ ⊢[PRAAx] le (scalarAt g.gridClock x+scalarAt g.gridClock x) (scalarAt pM x) :=
    le_congr (congrAdd hv hv).eqSymm hP.eqSymm (le_trans lG hpr)
  have hready := ready_of_point g pM zM BM R E W N l x hE hN hpoint zeroOffset hv hvp
  have gridC : Γ ⊢[PRAAx] le (E*(mass g x*quadratureCost R B T)) (Sm*nodeDen g x) :=
    grid_paid_of_level g l E (quadratureCost R B T) x hN hM hL hCheb' hl (le_congr (.eqRefl _) hv.eqSymm (le_refl _))
  have gridPaid : Γ ⊢[PRAAx] le (E*(mass g x*(primitiveCost R B T+cost B T))) (Sm*nodeDen g x) :=
    le_trans (mul_le_mul_left E (mul_le_mul_left _ (le_add_right _ _))) gridC
  have main := mellin_against_names_decay g pM zM BM r r₀ s₀ q d a b H j s' R E W Sm x t hq hd ho hc hb ha
    htw hrel hrs hXm hlm hE hW hR paid zeroOffset hready cover gridPaid hP hZ hB hWb twist
    modulus mesh horizon hT hTt hXt
  -- the four errors of the chain, at `m + 1`
  have eB : Γ ⊢[PRAAx] (succ (count q)*((two*(l+num 4))*((num 12)*(b*b))+one))*unit (succ m+two) ≐
      (succ (count q)*((two*(l+num 4))*((num 12)*B)+one))*unit (succ m+two) :=
    congrMul (congrMul (.eqRefl _) (congrAdd (congrMul (.eqRefl _) (congrMul (.eqRefl _) hB.eqSymm)) (.eqRefl _)))
      (.eqRefl _)
  have h₁ : Γ ⊢[PRAAx] le ((succ (count q)*decayError g BM Sm x)*unit (succ m+two)) (Sm*E) :=
    decay_error_small_cutoff g BM l Sm (succ (count q)) (succ m+two) E x hN hM hL hCheb' hl (le_refl _)
      (le_congr eB (.eqRefl _) hEd)
  have h₂ : Γ ⊢[PRAAx] le (twistBridgeError q a b j H T*unit (succ m+two)) (unit p) :=
    twist_bridge_small_wide S q a b j H T (succ m) p hb hσ (le_trans lB hpr)
  have h₃ : Γ ⊢[PRAAx] le (twistTailError q b*unit (succ m+two)) (unit t) := pays _ _
  have h₄ : Γ ⊢[PRAAx] le (twistClassError q b X r s'*unit (succ m+two)) (unit s'*unit r) :=
    twist_class_small q b r (succ m) lC
  have chain := chain_small (succ m) _ _ _ _ _ _ _ _ h₁ h₂ h₃ h₄
  have prin := principal_small b (succ m) r₀ hr₀
  have hS1 : Γ ⊢[PRAAx] le one (Sm*E) := positive_product _ _ (source_mass_positive _ x) hE
  have hD : Γ ⊢[PRAAx] le one (chainDen (Sm*E) (unit p) (unit t) (unit s'*unit r)) :=
    positive_product _ _ (positive_product _ _ (positive_product _ _ hS1 (unit_positive p)) (unit_positive t))
      (positive_product _ _ (unit_positive s') (unit_positive r))
  exact distance_radius_mono _ _ _ _ _ _ (positive_product _ _ hD (unit_positive r₀)) (unit_positive m)
    (combine_small chain prin) main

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
  let v := gridLevel E (scalarAt g.source.cutoff x) l (quadratureCost R (scalarAt BM x) (pw E W))
  have hr : Γ ⊢[PRAAx] le (widePrecisionLevel S q d b E W (succ m) r₀ v) r :=
    le_congr (congrAdd (congrAdd (.eqRefl _) (congrAdd (.eqRefl _) (congrAdd hv hv))) (.eqRefl _)) (.eqRefl _)
      (le_refl _)
  have hT : Γ ⊢[PRAAx] le (pw E W) (scalarAt g.source.cutoff x) := le_congr (.eqRefl _) cutoff.eqSymm (le_refl _)
  have hl : Γ ⊢[PRAAx] le (scalarAt g.source.cutoff x) (pw two l) :=
    le_congr cutoff.eqSymm (cutoff_power q b W m) (le_refl _)
  exact mellin_against_names_wide_small g pM zM BM S r r₀ r₀ q d a b H j R E W l x m hq hd ho hc hb ha hσ
    (decay_cutoff_large q b W m) (decay_cutoff_tail q b W m) hWb (le_refl _) (le_refl _) hr hR hpoint
    zeroOffset cover hv hP hZ hB twist modulus mesh hCheb hT hl

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.WideRightSchedule
