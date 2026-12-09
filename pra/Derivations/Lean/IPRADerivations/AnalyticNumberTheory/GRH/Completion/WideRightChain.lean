import IPRADerivations.AnalyticNumberTheory.GRH.Completion.DecayScheduleChain
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.WideRightNames

/-!
# The twisted Mellin quadrature against the Dirichlet names, with decaying endpoints

`DecayScheduleChain.mellin_against_twisted_decay` chains four distances (quadrature against its
Dirichlet prefix with decaying endpoints, the prefix against the residue sum at `T = E^W`, the tail
between the cutoffs `T` and `X`, the residue sum at `X` against the Taylor model) and then the
principal prefix against its name. Only the fourth step uses the Taylor tables, and with them
`a ≤ 3b`. This module runs the same chain with the fourth step replaced by
`WideRightNames.residue_against_name_model`, at the points

  `s = a/b + i·(j − bH)/b`,   `b < a`   (no upper bound on `Re s`, any `j`, `H`):

* `mellin_against_names_decay`:

      dist((count q + 1)·Q_d, I·(Σ_{o<count q} N_o(s) + principalName − Σ_{o ≤ count q} N^{(d)}_{e_o}(s)))
        ≤ (e·2^{r₀} + b⁴·D)/(D·2^{r₀}),

  where `N_o = charName q o (nameClock r b) a b j (bH)` is the name of `−L'/L(s, χ_o)`,
  `N^{(d)}_{e_o}` the name of `−L'/L(s, χ_o·(·|d))` at level `q·d`, `I = 1/(s(s−1))`, and `e/D` is
  literally the chained error of `mellin_against_twisted_decay` (the same four error terms).

Not proved here (explicit hypotheses, as in `mellin_against_twisted_decay` minus the Taylor stages
`hk`, `hk'`, the chart bound `h3` and the ordinate bounds `hj`, `hH`): the point and twist conditions
(`hq`, `hd`, `ho`, `hc`, `hb`, `ha`), the clock inequalities (`htw`, `hrel`, `hrs`, `hXm`, `hlm`), the
quadrature hypotheses (`hE`, `hW`, `hR`, `paid`, `zeroOffset`, `hready`, `cover`, `gridPaid`), the
matching of the Mellin data (`hP`, `hZ`, `hB`, `hWb`, `twist`, `modulus`, `mesh`, `horizon`, `hT`) and
the cutoff inequalities (`hTt`, `hXt`). The schedule that meets them is `WideRightSchedule`.
-/

set_option autoImplicit false
set_option maxHeartbeats 2400000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.WideRightChain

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
open MellinTwistCoefficient (residueBody)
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
open PrincipalRightVaryingMomentName (momentCutoff momentClock)
open PrincipalRightVaryingMomentRetiming (eulerPrefix)
open RawCharacterFractionalLogName (characterClock)
open RawCharacterFractionalLogWeight (stride)
open RetainedCharacterColumnCancellation (relativeColumnPrecision)
open SignedGammaWindowSelection.Grid (scalarAt)
open StageOneOverlapClassSum (headCutoff headPrecision headClock nameClock)
open WideRightNames (characterNames twistedNames twistedNameModel name_model_split residue_against_name_model)

variable {n : ℕ} {Γ : List (Fm PTm n)}

/-- **The twisted Mellin quadrature against the Dirichlet names and the principal name, with decaying
endpoints, for every `b < a`.** -/
theorem mellin_against_names_decay (g : Grid) (pM zM BM : PTm 1)
    (r r₀ s₀ q d a b H j s' R E W G x t : PTm n)
    -- the point, the level and the twist
    (hq : Γ ⊢[PRAAx] le one q) (hd : Γ ⊢[PRAAx] Primes.prime d)
    (ho : Γ ⊢[PRAAx] par d ≐ one) (hc : Γ ⊢[PRAAx] gcd q d ≐ one)
    (hb : Γ ⊢[PRAAx] le one b) (ha : Γ ⊢[PRAAx] lt b a)
    -- the twist clocks and the principal schedule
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
    let s := nameClock r b
    let I := atomFactor (mellinPoint a b j (b*H) b) (b*b)
    let e := chainNum (succ (count q)*decayError g BM G x) (sourceMass g.source x*E)
        (twistBridgeError q a b j H (pw E W)) (unit p) (twistTailError q b) (unit t)
        (twistClassError q b X r s') (unit s'*unit r)
    let D := chainDen (sourceMass g.source x*E) (unit p) (unit t) (unit s'*unit r)
    Γ ⊢[PRAAx] distanceBounded
      (qmul (StandardGaussianFiniteFolds.naturalPoint (succ (count q)))
        (sum (nodeBody g pM zM BM) (panels g (pw E W) x) x))
      (qmul I (qsub (qadd (characterNames q d s a b j (b*H)) (principalName q a b j H s₀))
        (twistedNames q d s a b j (b*H))))
      (e*unit r₀+((b*b*(b*b))*((zero+one)+zero))*D) (D*unit r₀) := by
  intro p X s I e D
  let K := headClock r a b j (b*H) b
  let T := pw E W
  let Cn := StandardGaussianFiniteFolds.naturalPoint (succ (count q))
  let zz := mellinPoint a b j (b*H) b
  let P := parameters q d (characterClock p) (weightData p K p a b j (b*H) b)
  let model := twistedNameModel q d s a b j (b*H) (eulerPrefix q p K p a b j (b*H) b X zero)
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
  -- 4. the residue sum at X against the name model
  have step₄ : Γ ⊢[PRAAx] distanceBounded (qmul I (sum (residueBody weightBody) X P)) (qmul I model)
      (twistClassError q b X r s') (unit s'*unit r) :=
    distance_mul_left_one hSR Ibound
      (residue_against_name_model r q d a b H j s' hq hd ho hc hb ha htw hrel)
  have chain : Γ ⊢[PRAAx] distanceBounded (qmul Cn (sum (nodeBody g pM zM BM) (panels g T x) x)) (qmul I model)
      e D :=
    MellinBridgeClassSum.triangle (positive_product _ _ (positive_product _ _ hS1 (unit_positive p)) (unit_positive t))
      hSR (MellinBridgeClassSum.triangle (positive_product _ _ hS1 (unit_positive p)) (unit_positive t)
        (MellinBridgeClassSum.triangle hS1 (unit_positive p) step₁ step₂) step₃) step₄
  -- the name model, split
  have main := distance_congr (.eqRefl _) (qmul_congr (.eqRefl I) (name_model_split q d s a b j (b*H) _)) (.eqRefl _)
    (.eqRefl _) chain
  -- the principal prefix against its name
  have hU : Γ ⊢[PRAAx] le one (unit r₀) := unit_positive r₀
  let cs := characterNames q d s a b j (b*H)
  let tw := twistedNames q d s a b j (b*H)
  have prin := principal_prefix_against_name r r₀ s₀ q a b H j hb ha hrs hXm hlm
  have pair := GaussianNameArithmetic.sum_distance _ _ _ _ _ _ _ hU (distance_refl_zero cs _ hU) prin
  have diff := distance_difference_same _ _ _ _ _ _ _ hU pair (distance_refl_zero tw _ hU)
  have scaled := distance_mul_left_one hU Ibound diff
  have hD : Γ ⊢[PRAAx] le one D :=
    positive_product _ _ (positive_product _ _ (positive_product _ _ hS1 (unit_positive _)) (unit_positive _)) hSR
  exact MellinBridgeClassSum.triangle hD hU main scaled

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.WideRightChain
