import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TwistScheduleErrors
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.MellinCostSmall

/-!
# The twisted Mellin quadrature against the logarithmic derivatives and the principal name, within `2^{-m}`

`MellinTwistPrincipal.mellin_against_twisted_named` compares `(count q + 1)·Q_d` (`Q_d` the prime
Mellin quadrature of the source with twist `d` at the cutoff `T = E^W`) with

  `I·(Σ_{o<count q} −P_o'/P_o(s) + principalName − Σ_{o ≤ count q} −P_{e_o}'/P_{e_o}(s))`

(`I = 1/(s(s−1))`, `P_o` the retained Taylor tables of level `q`, `e_o` the twists at level `q·d`,
`principalName` the name of `−L'/L(s, χ₀)` at precision `s₀`) within
`(e·2^{r₀} + b⁴·D)/(D·2^{r₀})`, `e/D` the four chained errors of the quadrature. This module chooses
all schedule parameters as programs and shows that the total error is at most `2^{-m}`: the chain
is run at `m + 1` (each error at most `2^{-(m+3)}`, `MellinCostSmall.chain_small`) and the
principal error `b⁴/2^{r₀}` is at most `2^{-(m+1)}`.

The choices (`m' = m + 1`, `bl = binaryLength`):

* the Taylor stage `k = twistStage r q d J b = taylorStage r q J b + taylorStage r (q·d) J b`;
* the tail level `t = twistTailLevel q b m' = bl(twistTailError q b) + m' + 2`;
* the Mellin cutoff base `E`: any `E ≥ quadratureError·2^{m'+2}` and `E ≥ 2^{2t}`, any `W ≥ b`;
* the principal precision: any `r₀ ≥ bl(b⁴) + m + 1` and any name precision `s₀ ≥ r₀`;
* the requested precision: any `r ≥ twistPrecisionLevel q d b E W m' r₀`, the sum of
  `bl(twistBridgeCap q b E^W) + m' + 2`, `bl(b⁴·columnError q) + m' + 3`, `t`, `bl E`,
  `2·columnBits q b m' + twistPhaseClock d 0`, `relativeColumnPrecision q 0`,
  `bl(momentCutoff r₀ b 0)` and `momentClock r₀ b 0`;
* the twist column precision `s' = twistColumnLevel q r b m'` (`TwistScheduleErrors`).

Results:

* `combine_small`: a chained error at most `2^{-(m+1)}` and a principal error at most `2^{-(m+1)}`
  give at most `2^{-m}`.
* `mellin_against_twisted_small`: under these choices,

      dist((count q + 1)·Q_d, I·(Σ_o −P_o'/P_o(s) + principalName − Σ_o −P_{e_o}'/P_{e_o}(s))) ≤ 2^{-m}.

* `mellin_against_twisted_scheduled`: the same with `r₀ = s₀ = bl(b⁴) + m + 1` and
  `r = twistPrecisionLevel q d b E W (m+1) r₀`.

Not proved here (explicit hypotheses of `mellin_against_twisted_small`): the hypotheses of the
quadrature on the grid `g` at the chosen `E`, `W` (`hR`, `zeroOffset`, `hready`, `cover`, `gridPaid`),
the matching of the Mellin data with the point and the source (`hP`, `hZ`, `hB`, `twist`, `modulus`,
`mesh`, `horizon`, `hT`), the conditions on the point (`hq`, `hb`, `ha`, `h3`, `hj`, `hH`, `hWb`) and on
the twist (`hd`: `d` prime, `ho`: `d` odd, `hc`: `gcd q d = 1`), and the lower bounds `hEm`, `hEt` on
`E` (as in `MellinCostSmall.mellin_against_class_sum_small`: whether a grid exists whose `gridPaid`
holds at an `E` above `quadratureError g BM q x·2^{m+3}` is not addressed).
-/

set_option autoImplicit false
set_option maxHeartbeats 2400000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TwistScheduleSmall

open_ipra
open LeanProofs.IPRA.Analysis
open GaussianCoefficientNameBounds (unit unit_positive)
open GaussianExponentialReference (unit_monotone)
open GaussianRationalHorner (qmul qadd positive_product)
open GaussianRationalMetric (distanceBounded qsub)
open GaussianRationalDistanceOrder (distance_radius_mono)
open GaussianRationalFiniteSum (sum)
open GaussianRootSchedule (binaryLength binary_length_correct)
open GaussianDyadicRowTail (cutoff)
open GeneratedExponentTables (count)
open MellinBridgeClassSum (chainNum chainDen quadratureError)
open MellinBridgePower (mellinPoint atomFactor)
open MellinCostSchedule (pays head_precision_later head_cutoff_large power_cutoff_large)
open MellinCostSmall (chain_small)
open MellinTwistClassSum (columnError)
open MellinTwistModel (twistedCharacterSum)
open MellinTwistPrincipal (principalName mellin_against_twisted_named)
open MellinTwistQuadrature (twistBridgeError twistTailError twistClassError)
open PrimeRemainderDyadicLaplaceQuadrature (Grid nodeDen)
open PrimeRemainderLegendreSampleReadback (twistPhaseClock)
open PrimeRemainderMellinActivePrimitive (primitiveCost)
open PrimeRemainderMellinCutoffKernel (cost)
open PrimeRemainderMellinDirichletPrefix (panels)
open PrimeRemainderMellinPrimePrimitive (ready)
open PrimeRemainderMellinPrimeRows (sourceMass source_mass_positive)
open PrimeRemainderMellinPrimeTranspose (covers nodeBody)
open PrimeWindowTowerCharactersSum (characterSum)
open PrincipalRightVaryingMomentName (momentCutoff momentClock)
open QuadraticRightBoxGrid (centeredVertex)
open RetainedCharacterColumnCancellation (relativeColumnPrecision)
open SignedGammaWindowSelection.Grid (scalarAt)
open StageOneOverlapClassSum (headCutoff headPrecision)
open StageOneOverlapLogDerivative (taylorStage)
open TwistScheduleErrors (columnBits twistColumnLevel twistBridgeCap twist_phase_fits relative_column_fits
  twist_class_small twist_bridge_small principal_cutoff principal_clock principal_small)

variable {n : ℕ} {Γ : List (Fm PTm n)}

/-! ### The parameter programs -/

/-- The Taylor stage of both levels `q` and `q·d`. -/
def twistStage (r q d J b : PTm n) : PTm n := taylorStage r q J b+taylorStage r (q*d) J b

/-- The tail level `t`: `twistTailError/2^t ≤ 2^{-(m+2)}`. -/
def twistTailLevel (q b m : PTm n) : PTm n := binaryLength (twistTailError q b)+(m+two)

/-- The lower bound of the requested precision `r` (chain level `m`, principal precision `r₀`). -/
def twistPrecisionLevel (q d b E W m r₀ : PTm n) : PTm n :=
  (binaryLength (twistBridgeCap q b (pw E W))+(m+two))+
    ((binaryLength ((b*b*(b*b))*columnError q)+succ (m+two))+
      (twistTailLevel q b m+
        (binaryLength E+
          ((two*columnBits q b m+twistPhaseClock d zero)+
            (relativeColumnPrecision q zero+
              (binaryLength (momentCutoff r₀ b zero)+momentClock r₀ b zero))))))

section Levels

variable (q d b E W m r₀ : PTm n)

theorem level_bridge :
    Γ ⊢[PRAAx] le (binaryLength (twistBridgeCap q b (pw E W))+(m+two)) (twistPrecisionLevel q d b E W m r₀) :=
  le_add_right _ _

theorem level_column :
    Γ ⊢[PRAAx] le (binaryLength ((b*b*(b*b))*columnError q)+succ (m+two)) (twistPrecisionLevel q d b E W m r₀) :=
  le_trans (le_add_right _ _) (le_add_left _ _)

theorem level_tail : Γ ⊢[PRAAx] le (twistTailLevel q b m) (twistPrecisionLevel q d b E W m r₀) := by
  unfold twistPrecisionLevel; ipra_le!

theorem level_mass : Γ ⊢[PRAAx] le (binaryLength E) (twistPrecisionLevel q d b E W m r₀) := by
  unfold twistPrecisionLevel; ipra_le!

theorem level_twist :
    Γ ⊢[PRAAx] le (two*columnBits q b m+twistPhaseClock d zero) (twistPrecisionLevel q d b E W m r₀) := by
  unfold twistPrecisionLevel; ipra_le!

theorem level_relative :
    Γ ⊢[PRAAx] le (relativeColumnPrecision q zero) (twistPrecisionLevel q d b E W m r₀) := by
  unfold twistPrecisionLevel; ipra_le!

theorem level_moment_cutoff :
    Γ ⊢[PRAAx] le (binaryLength (momentCutoff r₀ b zero)) (twistPrecisionLevel q d b E W m r₀) := by
  unfold twistPrecisionLevel; ipra_le!

theorem level_moment_clock :
    Γ ⊢[PRAAx] le (momentClock r₀ b zero) (twistPrecisionLevel q d b E W m r₀) := by
  unfold twistPrecisionLevel; ipra_le!

end Levels

/-! ### Combining the chain with the principal error -/

/-- A chained error `e/D ≤ 2^{-(m+1)}` and a principal error `B/U ≤ 2^{-(m+1)}` give
`(e·U + B·D)/(D·U) ≤ 2^{-m}`. -/
theorem combine_small {e D B U m : PTm n}
    (hc : Γ ⊢[PRAAx] le (e*unit (succ m)) (one*D)) (hp : Γ ⊢[PRAAx] le (B*unit (succ m)) U) :
    Γ ⊢[PRAAx] le ((e*U+(B*((zero+one)+zero))*D)*unit m) (one*(D*U)) := by
  have hs : Γ ⊢[PRAAx] unit (succ m) ≐ unit m*two := pw_succ two m
  refine Common.mul_cancel_le Common.one_le_two ?_
  ipra_le! with [mul_le_mul_right U (le_congr (congrMul (.eqRefl e) hs) (.eqRefl _) hc),
    mul_le_mul_right D (le_congr (congrMul (.eqRefl B) hs) (.eqRefl _) hp)]

/-! ### The combined statement -/

/-- **The twisted Mellin quadrature against the logarithmic derivatives right of one and the
principal name, within `2^{-m}`.** -/
theorem mellin_against_twisted_small (g : Grid) (pM zM BM : PTm 1)
    (r r₀ s₀ q d J a b H j R E W x m : PTm n)
    -- the point, the level and the twist
    (hq : Γ ⊢[PRAAx] le one q) (hd : Γ ⊢[PRAAx] Primes.prime d)
    (ho : Γ ⊢[PRAAx] par d ≐ one) (hc : Γ ⊢[PRAAx] gcd q d ≐ one)
    (hb : Γ ⊢[PRAAx] le one b)
    (ha : Γ ⊢[PRAAx] lt b a) (h3 : Γ ⊢[PRAAx] le a (num 3*b))
    (hj : Γ ⊢[PRAAx] le j (two*(b*H))) (hH : Γ ⊢[PRAAx] le H (J+num 8))
    -- the parameter choices
    (hEm : Γ ⊢[PRAAx] le (quadratureError g BM q x*unit (succ m+two)) E)
    (hEt : Γ ⊢[PRAAx] le (unit (two*twistTailLevel q b (succ m))) E)
    (hWb : Γ ⊢[PRAAx] le b W)
    (hr₀ : Γ ⊢[PRAAx] le (binaryLength (b*b*(b*b))+succ m) r₀)
    (hrs : Γ ⊢[PRAAx] le r₀ s₀)
    (hr : Γ ⊢[PRAAx] le (twistPrecisionLevel q d b E W (succ m) r₀) r)
    -- the Mellin quadrature (`finite_strict_right_dirichlet`)
    (hR : Γ ⊢[PRAAx] le one R)
    (zeroOffset : Γ ⊢[PRAAx] scalarAt g.offset x ≐ zero)
    (hready : Γ ⊢[PRAAx] ready g pM zM BM R (pw E W) (panels g (pw E W) x) x)
    (cover : Γ ⊢[PRAAx] covers g (panels g (pw E W) x) x)
    (gridPaid : Γ ⊢[PRAAx] le (E*(primitiveCost R (scalarAt BM x) (pw E W)+cost (scalarAt BM x) (pw E W)))
      (nodeDen g x))
    -- matching the Mellin data with the point and the source
    (hP : Γ ⊢[PRAAx] scalarAt pM x ≐ headPrecision r b)
    (hZ : Γ ⊢[PRAAx] scalarAt zM x ≐ mellinPoint a b j (b*H) b)
    (hB : Γ ⊢[PRAAx] scalarAt BM x ≐ b*b)
    (twist : Γ ⊢[PRAAx] scalarAt g.source.twist x ≐ d)
    (modulus : Γ ⊢[PRAAx] scalarAt g.source.modulus x ≐ q)
    (mesh : Γ ⊢[PRAAx] scalarAt g.source.mesh x ≐ GammaEulerConstantName.mesh (headPrecision r b))
    (horizon : Γ ⊢[PRAAx] le (GammaEulerConstantName.mesh (headPrecision r b)*pw E W)
      (scalarAt g.source.horizon x))
    (hT : Γ ⊢[PRAAx] le (pw E W) (scalarAt g.source.cutoff x)) :
    let k := twistStage r q d J b
    let I := atomFactor (mellinPoint a b j (b*H) b) (b*b)
    let z := centeredVertex J b H a j
    Γ ⊢[PRAAx] distanceBounded
      (qmul (StandardGaussianFiniteFolds.naturalPoint (succ (count q)))
        (sum (nodeBody g pM zM BM) (panels g (pw E W) x) x))
      (qmul I (qsub (qadd (characterSum q J k z) (principalName q a b j H s₀)) (twistedCharacterSum q d J k z)))
      one (unit m) := by
  intro k _I _z
  let p := headPrecision r b
  let t := twistTailLevel q b (succ m)
  let s' := twistColumnLevel q r b (succ m)
  have hpr : Γ ⊢[PRAAx] le r p := head_precision_later r b
  have lTw := le_trans (level_twist q d b E W (succ m) r₀) hr
  -- the derived hypotheses of `mellin_against_twisted_named`
  have hE : Γ ⊢[PRAAx] le one E := le_trans (unit_positive _) hEt
  have paidE : Γ ⊢[PRAAx] le E (unit (scalarAt pM x)) :=
    le_congr (.eqRefl _) (congrAp2 powF hP.eqSymm (.eqRefl two))
      (le_trans (binary_length_correct E).andE₁
        (unit_monotone (le_trans (le_trans (level_mass q d b E W (succ m) r₀) hr) hpr)))
  have main := mellin_against_twisted_named g pM zM BM r r₀ s₀ q d J k a b H j s' R E W x t hq hd ho hc hb
    ha h3 hj hH (le_add_right _ _) (le_add_left _ _) (twist_phase_fits q d r b (succ m) hb lTw)
    (relative_column_fits q d r b (succ m) hb lTw (le_trans (level_relative q d b E W (succ m) r₀) hr)) hrs
    (principal_cutoff r r₀ b hb (le_trans (level_moment_cutoff q d b E W (succ m) r₀) hr))
    (principal_clock r r₀ b (le_trans (level_moment_clock q d b E W (succ m) r₀) hr))
    hE (le_trans hb hWb) hR paidE zeroOffset hready cover gridPaid hP hZ hB hWb twist
    modulus mesh horizon hT (power_cutoff_large E W b t hWb hEt)
    (head_cutoff_large r b t hb (le_trans (level_tail q d b E W (succ m) r₀) hr))
  -- the four errors of the chain, at `m + 1`
  refine distance_radius_mono _ _ _ _ _ _ ?_ (unit_positive m)
    (combine_small
      (chain_small (succ m) _ _ _ _ _ _ _ _
        (le_trans hEm (le_congr (one_mul E) (.eqRefl _) (mul_le_mul_right E (source_mass_positive _ x))))
        (twist_bridge_small q a b j H (pw E W) (succ m) p hb h3
          (le_trans (le_trans (level_bridge q d b E W (succ m) r₀) hr) hpr))
        (pays (twistTailError q b) (succ m+two))
        (twist_class_small q b r (succ m) (le_trans (level_column q d b E W (succ m) r₀) hr)))
      (principal_small b (succ m) r₀ hr₀))
    main
  unfold chainDen
  ipra_pos [source_mass_positive (Γ := Γ) g.source x, hE, unit_positive (Γ := Γ) p,
    unit_positive (Γ := Γ) t, unit_positive (Γ := Γ) s', unit_positive (Γ := Γ) r, unit_positive (Γ := Γ) r₀]

/-- **The same, with the precisions fixed.** `r₀ = s₀ = bl(b⁴) + m + 1` and
`r = twistPrecisionLevel q d b E W (m+1) r₀`. -/
theorem mellin_against_twisted_scheduled (g : Grid) (pM zM BM : PTm 1)
    (q d J a b H j R E W x m : PTm n)
    (hq : Γ ⊢[PRAAx] le one q) (hd : Γ ⊢[PRAAx] Primes.prime d)
    (ho : Γ ⊢[PRAAx] par d ≐ one) (hc : Γ ⊢[PRAAx] gcd q d ≐ one)
    (hb : Γ ⊢[PRAAx] le one b)
    (ha : Γ ⊢[PRAAx] lt b a) (h3 : Γ ⊢[PRAAx] le a (num 3*b))
    (hj : Γ ⊢[PRAAx] le j (two*(b*H))) (hH : Γ ⊢[PRAAx] le H (J+num 8))
    (hEm : Γ ⊢[PRAAx] le (quadratureError g BM q x*unit (succ m+two)) E)
    (hEt : Γ ⊢[PRAAx] le (unit (two*twistTailLevel q b (succ m))) E)
    (hWb : Γ ⊢[PRAAx] le b W)
    (hR : Γ ⊢[PRAAx] le one R)
    (zeroOffset : Γ ⊢[PRAAx] scalarAt g.offset x ≐ zero)
    (hready : Γ ⊢[PRAAx] ready g pM zM BM R (pw E W) (panels g (pw E W) x) x)
    (cover : Γ ⊢[PRAAx] covers g (panels g (pw E W) x) x)
    (gridPaid : Γ ⊢[PRAAx] le (E*(primitiveCost R (scalarAt BM x) (pw E W)+cost (scalarAt BM x) (pw E W)))
      (nodeDen g x))
    (hP : Γ ⊢[PRAAx] scalarAt pM x ≐
      headPrecision (twistPrecisionLevel q d b E W (succ m) (binaryLength (b*b*(b*b))+succ m)) b)
    (hZ : Γ ⊢[PRAAx] scalarAt zM x ≐ mellinPoint a b j (b*H) b)
    (hB : Γ ⊢[PRAAx] scalarAt BM x ≐ b*b)
    (twist : Γ ⊢[PRAAx] scalarAt g.source.twist x ≐ d)
    (modulus : Γ ⊢[PRAAx] scalarAt g.source.modulus x ≐ q)
    (mesh : Γ ⊢[PRAAx] scalarAt g.source.mesh x ≐
      GammaEulerConstantName.mesh (headPrecision (twistPrecisionLevel q d b E W (succ m) (binaryLength (b*b*(b*b))+succ m)) b))
    (horizon : Γ ⊢[PRAAx] le (GammaEulerConstantName.mesh
        (headPrecision (twistPrecisionLevel q d b E W (succ m) (binaryLength (b*b*(b*b))+succ m)) b)*pw E W)
      (scalarAt g.source.horizon x))
    (hT : Γ ⊢[PRAAx] le (pw E W) (scalarAt g.source.cutoff x)) :
    let r₀ := binaryLength (b*b*(b*b))+succ m
    let r := twistPrecisionLevel q d b E W (succ m) r₀
    let k := twistStage r q d J b
    let I := atomFactor (mellinPoint a b j (b*H) b) (b*b)
    let z := centeredVertex J b H a j
    Γ ⊢[PRAAx] distanceBounded
      (qmul (StandardGaussianFiniteFolds.naturalPoint (succ (count q)))
        (sum (nodeBody g pM zM BM) (panels g (pw E W) x) x))
      (qmul I (qsub (qadd (characterSum q J k z) (principalName q a b j H r₀)) (twistedCharacterSum q d J k z)))
      one (unit m) := by
  intro r₀ r k I z
  exact mellin_against_twisted_small g pM zM BM r r₀ r₀ q d J a b H j R E W x m hq hd ho hc hb ha h3 hj hH
    hEm hEt hWb (le_refl _) (le_refl _) (le_refl _) hR zeroOffset hready cover gridPaid hP hZ hB twist modulus
    mesh horizon hT

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TwistScheduleSmall
