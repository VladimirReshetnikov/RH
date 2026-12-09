import IPRADerivations.AnalyticNumberTheory.GRH.Completion.EndpointDecayQuadrature
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.MellinTwistPrincipal

/-!
# The twisted Mellin quadrature against the logarithmic derivatives, with decaying endpoints

`MellinTwistPrincipal.mellin_against_twisted_named` chains four distances; the first is the prime Mellin
quadrature against its cutoff Dirichlet prefix (`PrimeRemainderMellinFiniteDirichlet.finite_strict_right_dirichlet`),
with the error `quadratureError = (count q + 1)·mass·(8B + 1)` over `sourceMass·E`, which is of size `N ≥ E^W` and
forces an empty source (`TwistGridObstruction`). This module runs the same chain with the first step replaced by
`EndpointDecayQuadrature.finite_strict_right_dirichlet_decay`:

* `mellin_against_twisted_decay`: with the observation clock paying `E^W·E ≤ 2^p` (`paid`, in place of
  `E ≤ 2^p`) and the grid clock paying `E·mass·(primitiveCost + cost) ≤ G·nodeDen` (`gridPaid`, any budget `G`),

      dist((count q + 1)·Q_d, I·(Σ_o −P_o'/P_o(s) + principalName − Σ_{o ≤ count q} −P_{e_o}'/P_{e_o}(s)))
        ≤ (e·2^{r₀} + b⁴·D)/(D·2^{r₀}),

  where `e/D = chainNum/chainDen` of the four errors, the first now `(count q + 1)·decayError g BM G x` over
  `sourceMass·E`, `decayError = harmonicMass·12B + G`; the other three and the principal error are those of
  `mellin_against_twisted_named`.

Not proved here (explicit hypotheses, as in `mellin_against_twisted_named`): the conditions on the point, the
level and the twist (`hq`, `hd`, `ho`, `hc`, `hb`, `ha`, `h3`, `hj`, `hH`), the stage and clock inequalities
(`hk`, `hk'`, `htw`, `hrel`, `hrs`, `hXm`, `hlm`), the quadrature hypotheses (`hE`, `hW`, `hR`, `paid`,
`zeroOffset`, `hready`, `cover`, `gridPaid`), the matching of the Mellin data (`hP`, `hZ`, `hB`, `hWb`, `twist`,
`modulus`, `mesh`, `horizon`, `hT`) and the cutoff inequalities (`hTt`, `hXt`). The schedule that meets them is
`DecayScheduleSmall`.
-/

set_option autoImplicit false
set_option maxHeartbeats 2400000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.DecayScheduleChain

open_ipra
open LeanProofs.IPRA.Analysis
open GaussianCoefficientNameBounds (unit unit_positive)
open GaussianFastValueCut (distance_difference_same)
open GaussianGammaEulerHeadShift (shifted)
open GaussianNamedDifferenceQuotient (separated)
open GaussianRationalDistanceOrder (distance_symmetric distance_congr)
open GaussianRationalFiniteSum (sum)
open GaussianRationalHorner (qmul qadd positive_product)
open GaussianRationalMetric (bounded distanceBounded qsub)
open GaussianRationalPowerDifference (distance_refl_zero)
open GaussianRationalRoundedPower (distance_mul_left_one)
open GaussianRationalSyntheticDivision (qmul_congr)
open GaussianDyadicRowTail (cutoff)
open GeneratedExponentTables (count)
open EndpointDecayQuadrature (decayError finite_strict_right_dirichlet_decay)
open MellinBridgeClassSum (chainNum chainDen)
open MellinBridgePower (mellinPoint atomFactor atom_factor_bound raw_clock_paid point_gap)
open MellinTwistBridge (dirichlet_against_residue)
open MellinTwistClassSum (residue_against_model)
open MellinTwistCoefficient (residueBody)
open MellinTwistColumns (twistedModel)
open MellinTwistModel (twistedCharacterSum twisted_model_split)
open MellinTwistPrincipal (principalName principal_prefix_against_name)
open MellinTwistQuadrature (twistBridgeError twistTailError twistClassError)
open MellinTwistTail (residue_tail)
open PrimeRemainderComplexFiniteEuler (weightBody weightData)
open PrimeRemainderDirectTwistedFubini (parameters)
open PrimeRemainderDyadicLaplaceQuadrature (Grid nodeDen)
open PrimeRemainderLegendreSampleReadback (twistPhaseClock)
open PrimeRemainderMellinActivePrimitive (primitiveCost)
open PrimeRemainderMellinCutoffKernel (cost)
open PrimeRemainderMellinDirichletPrefix (panels)
open PrimeRemainderMellinFiniteDirichlet (dirichletSum)
open PrimeRemainderMellinPrimePrimitive (ready mass)
open PrimeRemainderMellinPrimeRows (sourceMass source_mass_positive)
open PrimeRemainderMellinPrimeTranspose (covers nodeBody)
open PrimeWindowTowerCharactersSum (characterSum)
open PrincipalRightVaryingMomentName (momentCutoff momentClock)
open PrincipalRightVaryingMomentRetiming (eulerPrefix)
open QuadraticRightBoxGrid (centeredVertex)
open RawCharacterFractionalLogName (characterClock)
open RawCharacterFractionalLogWeight (stride)
open RetainedCharacterColumnCancellation (relativeColumnPrecision)
open SignedGammaWindowSelection.Grid (scalarAt)
open StageOneOverlapClassSum (headCutoff headPrecision headClock)
open StageOneOverlapLogDerivative (taylorStage)

variable {n : ℕ} {Γ : List (Fm PTm n)}

/-- **The twisted Mellin quadrature against the logarithmic derivatives and the principal name, with
decaying endpoints.** -/
theorem mellin_against_twisted_decay (g : Grid) (pM zM BM : PTm 1)
    (r r₀ s₀ q d J k a b H j s' R E W G x t : PTm n)
    -- the point, the level and the twist
    (hq : Γ ⊢[PRAAx] le one q) (hd : Γ ⊢[PRAAx] Primes.prime d)
    (ho : Γ ⊢[PRAAx] par d ≐ one) (hc : Γ ⊢[PRAAx] gcd q d ≐ one)
    (hb : Γ ⊢[PRAAx] le one b)
    (ha : Γ ⊢[PRAAx] lt b a) (h3 : Γ ⊢[PRAAx] le a (num 3*b))
    (hj : Γ ⊢[PRAAx] le j (two*(b*H))) (hH : Γ ⊢[PRAAx] le H (J+num 8))
    -- the stages, the twist clocks and the principal schedule
    (hk : Γ ⊢[PRAAx] le (taylorStage r q J b) k)
    (hk' : Γ ⊢[PRAAx] le (taylorStage r (q*d) J b) k)
    (htw : Γ ⊢[PRAAx] le (twistPhaseClock d s') (headPrecision r b))
    (hrel : Γ ⊢[PRAAx] le (relativeColumnPrecision q s') (headPrecision r b))
    (hrs : Γ ⊢[PRAAx] le r₀ s₀)
    (hXm : Γ ⊢[PRAAx] le (momentCutoff r₀ b zero) (headCutoff r b))
    (hlm : Γ ⊢[PRAAx] le (momentClock r₀ b zero) (headPrecision r b))
    -- the Mellin quadrature (`finite_strict_right_dirichlet_decay`)
    (hE : Γ ⊢[PRAAx] le one E) (hW : Γ ⊢[PRAAx] le one W) (hR : Γ ⊢[PRAAx] le one R)
    (paid : Γ ⊢[PRAAx] le (pw E W*E) (unit (scalarAt pM x)))
    (zeroOffset : Γ ⊢[PRAAx] scalarAt g.offset x ≐ zero)
    (hready : Γ ⊢[PRAAx] ready g pM zM BM R (pw E W) (panels g (pw E W) x) x)
    (cover : Γ ⊢[PRAAx] covers g (panels g (pw E W) x) x)
    (gridPaid : Γ ⊢[PRAAx] le (E*(mass g x*(primitiveCost R (scalarAt BM x) (pw E W)+cost (scalarAt BM x) (pw E W))))
      (G*nodeDen g x))
    -- matching the Mellin data with the point and the source
    (hP : Γ ⊢[PRAAx] scalarAt pM x ≐ headPrecision r b)
    (hZ : Γ ⊢[PRAAx] scalarAt zM x ≐ mellinPoint a b j (b*H) b)
    (hB : Γ ⊢[PRAAx] scalarAt BM x ≐ b*b)
    (hWb : Γ ⊢[PRAAx] le b W)
    (twist : Γ ⊢[PRAAx] scalarAt g.source.twist x ≐ d)
    (modulus : Γ ⊢[PRAAx] scalarAt g.source.modulus x ≐ q)
    (mesh : Γ ⊢[PRAAx] scalarAt g.source.mesh x ≐ GammaEulerConstantName.mesh (headPrecision r b))
    (horizon : Γ ⊢[PRAAx] le (GammaEulerConstantName.mesh (headPrecision r b)*pw E W)
      (scalarAt g.source.horizon x))
    (hT : Γ ⊢[PRAAx] le (pw E W) (scalarAt g.source.cutoff x))
    -- the two cutoffs past the tail scale
    (hTt : Γ ⊢[PRAAx] le (cutoff (stride one b) t) (pw E W))
    (hXt : Γ ⊢[PRAAx] le (cutoff (stride one b) t) (headCutoff r b)) :
    let p := headPrecision r b
    let X := headCutoff r b
    let I := atomFactor (mellinPoint a b j (b*H) b) (b*b)
    let z := centeredVertex J b H a j
    let e := chainNum (succ (count q)*decayError g BM G x) (sourceMass g.source x*E)
        (twistBridgeError q a b j H (pw E W)) (unit p) (twistTailError q b) (unit t)
        (twistClassError q b X r s') (unit s'*unit r)
    let D := chainDen (sourceMass g.source x*E) (unit p) (unit t) (unit s'*unit r)
    Γ ⊢[PRAAx] distanceBounded
      (qmul (StandardGaussianFiniteFolds.naturalPoint (succ (count q)))
        (sum (nodeBody g pM zM BM) (panels g (pw E W) x) x))
      (qmul I (qsub (qadd (characterSum q J k z) (principalName q a b j H s₀)) (twistedCharacterSum q d J k z)))
      (e*unit r₀+((b*b*(b*b))*((zero+one)+zero))*D) (D*unit r₀) := by
  intro p X I z e D
  let K := headClock r a b j (b*H) b
  let T := pw E W
  let Cn := StandardGaussianFiniteFolds.naturalPoint (succ (count q))
  let zz := mellinPoint a b j (b*H) b
  let P := parameters q d (characterClock p) (weightData p K p a b j (b*H) b)
  let model := twistedModel q d J k z (eulerPrefix q p K p a b j (b*H) b X zero)
  have hS1 : Γ ⊢[PRAAx] le one (sourceMass g.source x*E) := positive_product _ _ (source_mass_positive _ x) hE
  have hSR : Γ ⊢[PRAAx] le one (unit s'*unit r) := positive_product _ _ (unit_positive s') (unit_positive r)
  -- separation of the Mellin point, from the quadrature
  have sep : Γ ⊢[PRAAx] separated zz (b*b) := by
    ipra_eqSubsts (separated (var 0) (var 1) : Fm PTm 2) with [hZ,hB] from hready.andE₁
      using [GaussianNamedDifferenceQuotient.subst_separated]
  have sep' : Γ ⊢[PRAAx] separated (shifted zz (b*b)) (b*b) := by
    ipra_eqSubsts (separated (shifted (var 0) (var 1)) (var 1) : Fm PTm 2) with [hZ,hB] from hready.andE₂.andE₁
      using [GaussianNamedDifferenceQuotient.subst_separated,GaussianGammaEulerHeadShift.subst_shifted]
  have Ibound : Γ ⊢[PRAAx] bounded I (b*b*(b*b)) one := atom_factor_bound zz (b*b) sep sep'
  -- 1. the quadrature against its Dirichlet prefix, with decaying endpoints
  have gap : Γ ⊢[PRAAx] PrimeRemainderMellinStrictRight.gap (scalarAt zM x) (scalarAt BM x) W := by
    ipra_eqSubsts (PrimeRemainderMellinStrictRight.gap (var 0) (var 1) (var 2) : Fm PTm 3)
      with [hZ.eqSymm,hB.eqSymm,.eqRefl W] from point_gap a b j (b*H) b W ha hWb
      using [PrimeRemainderMellinStrictRight.subst_gap]
  have quad := finite_strict_right_dirichlet_decay g pM zM BM R E W G x hE hW hR paid gap zeroOffset hready cover
    gridPaid
  have step₁ : Γ ⊢[PRAAx] distanceBounded (qmul Cn (sum (nodeBody g pM zM BM) (panels g T x) x))
      (qmul Cn (dirichletSum g pM zM BM T x)) (succ (count q)*decayError g BM G x) (sourceMass g.source x*E) :=
    distance_symmetric _ _ _ _ hS1
      (distance_mul_left_one hS1 (CharacterPiRadius.natural_point_bounded _) quad)
  -- 2. the Dirichlet prefix against the residue sum at T
  have hX1 : Γ ⊢[PRAAx] le one X := le_trans (unit_positive _) hXt
  have step₂ : Γ ⊢[PRAAx] distanceBounded (qmul Cn (dirichletSum g pM zM BM T x))
      (qmul I (sum (residueBody weightBody) T P)) (twistBridgeError q a b j H T) (unit p) :=
    dirichlet_against_residue g pM zM BM q d (characterClock p) p K p a b j (b*H) b T x hb hb hP hZ hB
      twist modulus mesh horizon hT (raw_clock_paid X p a b j (b*H) b hX1) sep sep'
  -- 3. the tail between the cutoffs T and X
  have h7 : Γ ⊢[PRAAx] le (num 7) p := le_add_right _ _
  have step₃ : Γ ⊢[PRAAx] distanceBounded (qmul I (sum (residueBody weightBody) T P))
      (qmul I (sum (residueBody weightBody) X P)) (twistTailError q b) (unit t) :=
    distance_mul_left_one (unit_positive t) Ibound
      (residue_tail q d (characterClock p) p K p a b j (b*H) b T X t hb ha h7 hb hTt hXt)
  -- 4. the residue sum at X against the model
  have step₄ : Γ ⊢[PRAAx] distanceBounded (qmul I (sum (residueBody weightBody) X P)) (qmul I model)
      (twistClassError q b X r s') (unit s'*unit r) :=
    distance_mul_left_one hSR Ibound
      (residue_against_model r q d J k a b H j s' hq hd ho hc hb ha h3 hj hH hk hk' htw hrel)
  have chain : Γ ⊢[PRAAx] distanceBounded (qmul Cn (sum (nodeBody g pM zM BM) (panels g T x) x)) (qmul I model)
      e D :=
    MellinBridgeClassSum.triangle (positive_product _ _ (positive_product _ _ hS1 (unit_positive p)) (unit_positive t))
      hSR (MellinBridgeClassSum.triangle (positive_product _ _ hS1 (unit_positive p)) (unit_positive t)
        (MellinBridgeClassSum.triangle hS1 (unit_positive p) step₁ step₂) step₃) step₄
  -- the twisted model, split
  have main := distance_congr (.eqRefl _) (qmul_congr (.eqRefl I) (twisted_model_split q d J k z _)) (.eqRefl _)
    (.eqRefl _) chain
  -- the principal prefix against its name
  have hU : Γ ⊢[PRAAx] le one (unit r₀) := unit_positive r₀
  let cs := characterSum q J k z
  let tw := twistedCharacterSum q d J k z
  have prin := principal_prefix_against_name r r₀ s₀ q a b H j hb ha hrs hXm hlm
  have pair := GaussianNameArithmetic.sum_distance _ _ _ _ _ _ _ hU (distance_refl_zero cs _ hU) prin
  have diff := distance_difference_same _ _ _ _ _ _ _ hU pair (distance_refl_zero tw _ hU)
  have scaled := distance_mul_left_one hU Ibound diff
  have hD : Γ ⊢[PRAAx] le one D :=
    positive_product _ _ (positive_product _ _ (positive_product _ _ hS1 (unit_positive _)) (unit_positive _)) hSR
  exact MellinBridgeClassSum.triangle hD hU main scaled

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.DecayScheduleChain
