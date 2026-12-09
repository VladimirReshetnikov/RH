import IPRADerivations.AnalyticNumberTheory.GRH.Completion.DecayScheduleSmall

/-!
# A cutoff base that meets the decayed lower bounds, and the scheduled twisted identity

`DecayScheduleSmall.mellin_against_twisted_decay_small` asks of the Mellin cutoff base `E`

  `hEd`: `(count q + 1)·(2(l+4)·12b² + 1)·2^{m+3} ≤ E`,   `hEt`: `2^{2t} ≤ E`   (`t = twistTailLevel q b (m+1)`),

where the source cutoff satisfies `E^W ≤ N ≤ 2^l`. With `N = E^W` and `E = 2^{2K}` one may take `l = 2K·W`, and
`hEd` reads `c·(2(2KW+4)·12b² + 1)·2^{m+3} ≤ 4^K`: the left side is at most `K·C₀`,
`C₀ = c·(2(2W+4)·12b² + 1)·2^{m+3}`, so it holds once `K ≥ C₀` (as `K·K ≤ 2^K·2^K`). The programs:

* `decayConst q b W m = C₀`, `decayExponent q b W m = K = C₀ + t`, `decayCutoff q b W m = E = 2^{K+K}`,
  `decayLog q b W m = l = (K+K)·W`.
* `cutoff_power`: `E^W = 2^l` (so `N = E^W` satisfies `E^W ≤ N ≤ 2^l`).
* `decay_cutoff_large`: `hEd` holds at `E` and `l`; `decay_cutoff_tail`: `hEt` holds at `E`. This is the
  non-vacuity of the decayed schedule: unlike `quadratureError·2^{m+3} ≤ E` (which with `E^W ≤ N` forces
  `mass = 0`, `TwistGridObstruction.twisted_small_forces_empty`), the decayed lower bound does not involve the
  source mass and is met by an explicit program of `q`, `b`, `W`, `m`.
* `mellin_against_twisted_decay_scheduled`: `mellin_against_twisted_decay_small` with `E = decayCutoff`,
  `N = E^W`, `l = decayLog`, `r₀ = s₀ = bl(b⁴) + m + 1`, and the requested precision
  `r = decayPrecisionLevel q d b E W (m+1) r₀ v` at the grid clock `v` of the grid:

      dist((count q + 1)·Q_d, I·(Σ_o −P_o'/P_o(s) + principalName − Σ_o −P_{e_o}'/P_{e_o}(s))) ≤ 2^{-m}.

Not proved here (explicit hypotheses of `mellin_against_twisted_decay_scheduled`): the conditions on the point,
the level and the twist (`hq`, `hd`, `ho`, `hc`, `hb`, `ha`, `h3`, `hj`, `hH`, `hWb`), the four point conditions
`hpoint` of `ready` (separation of the Mellin point and of its shift, the two radius conditions on `R`) and `hR`, the
zero offset and the covering of the panels (`zeroOffset`, `cover`), the grid clock `hv` (an equation fixing the
grid's clock), the matching of the Mellin data with the point and the source (`hP`, `hZ`, `hB`, `twist`, `modulus`,
`mesh`, `cutoff`) and the horizon `M·2^{4N} ≤ Hz` (`hCheb`, a lower bound on a free field of the source). None of
these constrains `E` from above.
-/

set_option autoImplicit false
set_option maxHeartbeats 2400000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.DecayScheduleFeasible

open_ipra
open LeanProofs.IPRA.Analysis
open GaussianCoefficientNameBounds (unit unit_positive)
open GaussianExponentialReference (unit_monotone)
open GaussianGammaEulerHeadShift (shifted)
open GaussianNamedDifferenceQuotient (separated)
open GaussianRationalHorner (qmul qadd positive_product)
open GaussianRationalMetric (distanceBounded qsub)
open GaussianRationalFiniteSum (sum)
open GaussianRootSchedule (binaryLength)
open GeneratedExponentTables (count)
open DecayScheduleHarmonic (gridLevel)
open DecayScheduleSmall (quadratureCost decayPrecisionLevel mellin_against_twisted_decay_small)
open MellinBridgePower (mellinPoint atomFactor)
open MellinTwistModel (twistedCharacterSum)
open MellinTwistPrincipal (principalName)
open PrimeRemainderDyadicLaplaceQuadrature (Grid)
open PrimeRemainderMellinDirichletPrefix (panels)
open PrimeRemainderMellinPrimeTranspose (covers nodeBody)
open PrimeWindowTowerCharactersSum (characterSum)
open QuadraticRightBoxGrid (centeredVertex)
open SignedGammaWindowSelection.Grid (scalarAt)
open StageOneOverlapClassSum (headPrecision)
open TwistScheduleSmall (twistStage twistTailLevel)

variable {n : ℕ} {Γ : List (Fm PTm n)}

/-! ### The programs -/

/-- `C₀ = (count q + 1)·(2(2W+4)·12b² + 1)·2^{m+3}`. -/
def decayConst (q b W m : PTm n) : PTm n :=
  succ (count q)*((two*(two*W+num 4))*((num 12)*(b*b))+one)*unit (succ m+two)

/-- The exponent `K = C₀ + t`, `t` the tail level at `m + 1`. -/
def decayExponent (q b W m : PTm n) : PTm n := decayConst q b W m+twistTailLevel q b (succ m)

/-- The cutoff base `E = 2^{K+K}`. -/
def decayCutoff (q b W m : PTm n) : PTm n := unit (decayExponent q b W m+decayExponent q b W m)

/-- The bit bound `l = (K+K)·W` of the source cutoff `N = E^W`. -/
def decayLog (q b W m : PTm n) : PTm n := (decayExponent q b W m+decayExponent q b W m)*W

/-! ### The lower bounds hold -/

theorem le_unit_self (K : PTm n) : Γ ⊢[PRAAx] le K (unit K) :=
  le_trans (le_succ_self K) (RationalClosure.succ_le_two_pow K)

theorem const_positive (q b W m : PTm n) : Γ ⊢[PRAAx] le one (decayConst q b W m) :=
  positive_product _ _ (positive_product _ _ (Common.one_le_succ _) (le_add_left one _)) (unit_positive _)

/-- `E^W = 2^l`. -/
theorem cutoff_power (q b W m : PTm n) :
    Γ ⊢[PRAAx] pw (decayCutoff q b W m) W ≐ pw two (decayLog q b W m) :=
  pw_pow two _ W

/-- **The decayed lower bound holds at the chosen cutoff.** -/
theorem decay_cutoff_large (q b W m : PTm n) :
    Γ ⊢[PRAAx] le ((succ (count q)*((two*(decayLog q b W m+num 4))*((num 12)*(b*b))+one))*unit (succ m+two))
      (decayCutoff q b W m) := by
  let c := succ (count q)
  let A := (num 12)*(b*b)
  let u := unit (succ m+two)
  let K := decayExponent q b W m
  let Y := (two*(two*W+num 4))*A+one
  have hC : Γ ⊢[PRAAx] le one ((c*Y)*u) := const_positive q b W m
  have hCK : Γ ⊢[PRAAx] le ((c*Y)*u) K := le_add_right _ _
  have hK : Γ ⊢[PRAAx] le one K := le_trans hC hCK
  have hint : Γ ⊢[PRAAx] le (one*(num 8*A+one)) (K*(num 8*A+one)) := mul_le_mul_right _ hK
  have hX : Γ ⊢[PRAAx] le ((two*((K+K)*W+num 4))*A+one) (K*((two*(two*W+num 4))*A+one)) := by
    ipra_le! with [hint]
  have h1 : Γ ⊢[PRAAx] le ((c*((two*((K+K)*W+num 4))*A+one))*u) (K*((c*Y)*u)) :=
    le_congr (.eqRefl _) (by ipra_ring) (mul_le_mul_right u (mul_le_mul_left c (show Γ ⊢[PRAAx] le _ (K*Y) from hX)))
  have h2 : Γ ⊢[PRAAx] le (K*((c*Y)*u)) (K*K) := mul_le_mul_left K hCK
  have h3 : Γ ⊢[PRAAx] le (K*K) (unit K*unit K) := Common.mul_le_mul (le_unit_self K) (le_unit_self K)
  have h4 : Γ ⊢[PRAAx] unit K*unit K ≐ unit (K+K) := (pw_add two K K).eqSymm
  exact le_trans h1 (le_trans h2 (le_congr (.eqRefl _) h4 h3))

/-- **The tail lower bound holds at the chosen cutoff.** -/
theorem decay_cutoff_tail (q b W m : PTm n) :
    Γ ⊢[PRAAx] le (unit (two*twistTailLevel q b (succ m))) (decayCutoff q b W m) := by
  let t := twistTailLevel q b (succ m)
  let K := decayExponent q b W m
  have htK : Γ ⊢[PRAAx] le t K := le_add_left _ _
  have h2 : Γ ⊢[PRAAx] le (two*t) (K+K) := by ipra_le! with [htK]
  exact unit_monotone h2

/-! ### The scheduled identity -/

/-- **The twisted Mellin identity within `2^{-m}`, with decaying endpoints, on an explicit schedule.** The
cutoff base is `E = decayCutoff q b W m`, the source cutoff is `E^W`, and the requested precision is the decayed
level at the grid clock of the grid. -/
theorem mellin_against_twisted_decay_scheduled (g : Grid) (pM zM BM : PTm 1)
    (q d J a b H j R W x m : PTm n)
    -- the point, the level and the twist
    (hq : Γ ⊢[PRAAx] le one q) (hd : Γ ⊢[PRAAx] Primes.prime d)
    (ho : Γ ⊢[PRAAx] par d ≐ one) (hc : Γ ⊢[PRAAx] gcd q d ≐ one)
    (hb : Γ ⊢[PRAAx] le one b)
    (ha : Γ ⊢[PRAAx] lt b a) (h3 : Γ ⊢[PRAAx] le a (num 3*b))
    (hj : Γ ⊢[PRAAx] le j (two*(b*H))) (hH : Γ ⊢[PRAAx] le H (J+num 8))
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
    (hP : Γ ⊢[PRAAx] scalarAt pM x ≐ headPrecision (decayPrecisionLevel q d b (decayCutoff q b W m) W (succ m)
      (binaryLength (b*b*(b*b))+succ m) (scalarAt g.gridClock x)) b)
    (hZ : Γ ⊢[PRAAx] scalarAt zM x ≐ mellinPoint a b j (b*H) b)
    (hB : Γ ⊢[PRAAx] scalarAt BM x ≐ b*b)
    (twist : Γ ⊢[PRAAx] scalarAt g.source.twist x ≐ d)
    (modulus : Γ ⊢[PRAAx] scalarAt g.source.modulus x ≐ q)
    (mesh : Γ ⊢[PRAAx] scalarAt g.source.mesh x ≐ GammaEulerConstantName.mesh (headPrecision
      (decayPrecisionLevel q d b (decayCutoff q b W m) W (succ m) (binaryLength (b*b*(b*b))+succ m)
        (scalarAt g.gridClock x)) b))
    (hCheb : Γ ⊢[PRAAx] le (GammaEulerConstantName.mesh (headPrecision
      (decayPrecisionLevel q d b (decayCutoff q b W m) W (succ m) (binaryLength (b*b*(b*b))+succ m)
        (scalarAt g.gridClock x)) b)*pw two (two*(two*scalarAt g.source.cutoff x))) (scalarAt g.source.horizon x))
    (cutoff : Γ ⊢[PRAAx] scalarAt g.source.cutoff x ≐ pw (decayCutoff q b W m) W) :
    let E := decayCutoff q b W m
    let r₀ := binaryLength (b*b*(b*b))+succ m
    let r := decayPrecisionLevel q d b E W (succ m) r₀ (scalarAt g.gridClock x)
    let k := twistStage r q d J b
    let I := atomFactor (mellinPoint a b j (b*H) b) (b*b)
    let z := centeredVertex J b H a j
    Γ ⊢[PRAAx] distanceBounded
      (qmul (StandardGaussianFiniteFolds.naturalPoint (succ (count q)))
        (sum (nodeBody g pM zM BM) (panels g (pw E W) x) x))
      (qmul I (qsub (qadd (characterSum q J k z) (principalName q a b j H r₀)) (twistedCharacterSum q d J k z)))
      one (unit m) := by
  intro E r₀ r k I z
  let l := decayLog q b W m
  let v := gridLevel E (scalarAt g.source.cutoff x) l (quadratureCost R (scalarAt BM x) (pw E W))
  have hr : Γ ⊢[PRAAx] le (decayPrecisionLevel q d b E W (succ m) r₀ v) r :=
    le_congr (congrAdd (.eqRefl _) (congrAdd (.eqRefl _) (congrAdd hv hv))) (.eqRefl _) (le_refl _)
  have hT : Γ ⊢[PRAAx] le (pw E W) (scalarAt g.source.cutoff x) := le_congr (.eqRefl _) cutoff.eqSymm (le_refl _)
  have hl : Γ ⊢[PRAAx] le (scalarAt g.source.cutoff x) (pw two l) :=
    le_congr cutoff.eqSymm (cutoff_power q b W m) (le_refl _)
  exact mellin_against_twisted_decay_small g pM zM BM r r₀ r₀ q d J a b H j R E W l x m hq hd ho hc hb ha h3 hj
    hH (decay_cutoff_large q b W m) (decay_cutoff_tail q b W m) hWb (le_refl _) (le_refl _) hr hR hpoint
    zeroOffset cover hv hP hZ hB twist modulus mesh hCheb hT hl

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.DecayScheduleFeasible
