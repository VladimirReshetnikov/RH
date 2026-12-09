import IPRADerivations.AnalyticNumberTheory.GRH.Completion.MellinTwistBridge
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.MellinTwistTail
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.MellinTwistClassSum

/-!
# The twisted prime Mellin quadrature against the logarithmic derivatives right of one

This is `MellinBridgeClassSum.mellin_against_class_sum` for a source with twist `d`, an odd prime
coprime to the modulus `q`. The point is

  `s = a/b + i·(j − b·H)/b`,   `b < a ≤ 3b`,   `j ≤ 2bH`,   `H ≤ J + 8`,

with Mellin numerator `z = mellinPoint a b j (bH) b`, denominator `B = b²`, atom factor
`I = atomFactor z B = 1/(s(s−1))`. The Mellin coefficient of the source is
`[m ≡ 1 (q)]·(1 − (m|d))·Λ(m)`. With `Q` the finite prime Mellin quadrature at the cutoff `T = E^W`,

  `mellin_against_twisted_class_sum`:
  `(count q + 1)·Q` is within `chainNum e₁ d₁ e₂ d₂ e₃ d₃ e₄ d₄ / chainDen d₁ d₂ d₃ d₄` of

      I · twistedModel
        = I · ( Σ_{o < count q} ( −P_o'/P_o(s) − (−P_{e_o}'/P_{e_o}(s)) )
                + principal Euler prefix at X − (−P_{e_C}'/P_{e_C}(s)) ),

  where `P_o` is the retained Taylor table of the character `o` of level `q`, `e_o` the ordinal at
  level `q·d` of its quadratic twist `χ_o·(·|d)` (`PrimeRemainderTwistOrdinal.table`), `C = count q`
  (so `e_C` is the twist of the principal character), and `X = headCutoff r b`. Equivalently
  (`MellinTwistModel.twisted_model_split`): the untwisted model
  `Σ_o −P_o'/P_o + principal prefix` minus `Σ_{o ≤ count q} −P_{e_o}'/P_{e_o}`. The errors are
  * `e₁/d₁`: the quadrature against its Dirichlet prefix (as in the untwisted case);
  * `e₂/d₂ = T·(binaryLength T·2(count q+1))·(B²·(costSum T + 2))/2^p`: the Dirichlet prefix
    against `I` times the residue sum (`MellinTwistBridge.dirichlet_against_residue`);
  * `e₃/d₃ = B²·4·residueCap q b·2b/2^t`: the residue sum at `T` against the residue sum at `X`
    (`MellinTwistTail.residue_tail`);
  * `e₄/d₄ = B²·(signedError·2^r + columnError·2^{s'})/(2^{s'}·2^r)`: the residue sum at `X`
    against the model (`MellinTwistClassSum.residue_against_model`), times `|I| ≤ B²`.

Not proved here (explicit hypotheses or absent from the statement):
* the principal column: the principal Euler prefix at `X` is not compared with an analytic object;
* the matching of the Mellin data with the point and the quadrature hypotheses of
  `finite_strict_right_dirichlet` (as in `mellin_against_class_sum`); the cutoff inequalities
  `hTt`, `hXt`; the stage inequalities `hk` (level `q`) and `hk'` (level `q·d`); the clock
  inequalities `htw`, `hrel` between the twist precision `s'` and `headPrecision r b`;
* no bound of `costSum T` against `2^p`.
-/

set_option autoImplicit false
set_option maxHeartbeats 2400000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.MellinTwistQuadrature

open_ipra
open LeanProofs.IPRA.Analysis
open GaussianCoefficientNameBounds (unit unit_positive)
open GaussianGammaEulerHeadShift (shifted)
open GaussianNamedDifferenceQuotient (separated)
open GaussianRationalHorner (qmul positive_product)
open GaussianRationalMetric (bounded distanceBounded)
open GaussianRationalDistanceOrder (distance_symmetric)
open GaussianRationalFiniteSum (sum)
open GaussianRationalRoundedPower (distance_mul_left_one)
open GaussianRootSchedule (binaryLength)
open GaussianDyadicRowTail (cutoff)
open GeneratedExponentTables (count)
open MellinBridgeClassSum (chainNum chainDen quadratureError)
open MellinBridgePower (mellinPoint atomFactor atom_factor_bound raw_clock_paid point_gap)
open MellinBridgeSum (costSum)
open MellinTwistBridge (dirichlet_against_residue)
open MellinTwistClassSum (signedError columnError residue_against_model)
open MellinTwistCoefficient (residueBody)
open MellinTwistColumns (twistedModel)
open MellinTwistTail (residueCap residue_tail)
open PrimeRemainderComplexFiniteEuler (weightBody weightData)
open PrimeRemainderDirectTwistedFubini (parameters)
open PrimeRemainderDyadicLaplaceQuadrature (Grid nodeDen)
open PrimeRemainderLegendreSampleReadback (twistPhaseClock)
open PrimeRemainderMellinActivePrimitive (primitiveCost)
open PrimeRemainderMellinCutoffKernel (cost)
open PrimeRemainderMellinDirichletPrefix (panels)
open PrimeRemainderMellinFiniteDirichlet (dirichletSum finite_strict_right_dirichlet)
open PrimeRemainderMellinPrimePrimitive (ready mass)
open PrimeRemainderMellinPrimeRows (sourceMass source_mass_positive)
open PrimeRemainderMellinPrimeTranspose (covers nodeBody)
open PrincipalRightVaryingMomentRetiming (eulerPrefix)
open QuadraticRightBoxGrid (centeredVertex)
open RawCharacterFractionalLogName (characterClock)
open RawCharacterFractionalLogWeight (stride)
open RetainedCharacterColumnCancellation (relativeColumnPrecision)
open SignedGammaWindowSelection.Grid (scalarAt)
open StageOneOverlapClassSum (headCutoff headPrecision headClock)
open StageOneOverlapLogDerivative (taylorStage)

variable {n : ℕ} {Γ : List (Fm PTm n)}

/-- The error of the twisted coefficient identity and the power bridge at the cutoff `T`. -/
def twistBridgeError (q a b j H T : PTm n) : PTm n :=
  T*((binaryLength T*(succ (count q)*two))*((b*b*(b*b))*(costSum T a b j (b*H) b+two)))

/-- The tail error of the residue sum between two cutoffs past `2^{2b·t}`, times `|I| ≤ b⁴`. -/
def twistTailError (q b : PTm n) : PTm n := (b*b*(b*b))*(num 4*(residueCap q b*stride one b))

/-- The error of `residue_against_model`, times `|I| ≤ b⁴`. -/
def twistClassError (q b X r s : PTm n) : PTm n :=
  (b*b*(b*b))*(signedError q X*unit r+columnError q*unit s)

/-- **The twisted Mellin quadrature against the logarithmic derivatives right of one.** -/
theorem mellin_against_twisted_class_sum (g : Grid) (pM zM BM : PTm 1)
    (r q d J k a b H j s' R E W x t : PTm n)
    -- the point, the level and the twist
    (hq : Γ ⊢[PRAAx] le one q) (hd : Γ ⊢[PRAAx] Primes.prime d)
    (ho : Γ ⊢[PRAAx] par d ≐ one) (hc : Γ ⊢[PRAAx] gcd q d ≐ one)
    (hb : Γ ⊢[PRAAx] le one b)
    (ha : Γ ⊢[PRAAx] lt b a) (h3 : Γ ⊢[PRAAx] le a (num 3*b))
    (hj : Γ ⊢[PRAAx] le j (two*(b*H))) (hH : Γ ⊢[PRAAx] le H (J+num 8))
    -- the stages of the two levels and the twist clocks
    (hk : Γ ⊢[PRAAx] le (taylorStage r q J b) k)
    (hk' : Γ ⊢[PRAAx] le (taylorStage r (q*d) J b) k)
    (htw : Γ ⊢[PRAAx] le (twistPhaseClock d s') (headPrecision r b))
    (hrel : Γ ⊢[PRAAx] le (relativeColumnPrecision q s') (headPrecision r b))
    -- the Mellin quadrature (`finite_strict_right_dirichlet`)
    (hE : Γ ⊢[PRAAx] le one E) (hW : Γ ⊢[PRAAx] le one W) (hR : Γ ⊢[PRAAx] le one R)
    (paidE : Γ ⊢[PRAAx] le E (unit (scalarAt pM x)))
    (zeroOffset : Γ ⊢[PRAAx] scalarAt g.offset x ≐ zero)
    (hready : Γ ⊢[PRAAx] ready g pM zM BM R (pw E W) (panels g (pw E W) x) x)
    (cover : Γ ⊢[PRAAx] covers g (panels g (pw E W) x) x)
    (gridPaid : Γ ⊢[PRAAx] le (E*(primitiveCost R (scalarAt BM x) (pw E W)+cost (scalarAt BM x) (pw E W)))
      (nodeDen g x))
    -- matching the Mellin data with the point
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
    let K := headClock r a b j (b*H) b
    let X := headCutoff r b
    let I := atomFactor (mellinPoint a b j (b*H) b) (b*b)
    let z := centeredVertex J b H a j
    Γ ⊢[PRAAx] distanceBounded
      (qmul (StandardGaussianFiniteFolds.naturalPoint (succ (count q)))
        (sum (nodeBody g pM zM BM) (panels g (pw E W) x) x))
      (qmul I (twistedModel q d J k z (eulerPrefix q p K p a b j (b*H) b X zero)))
      (chainNum (quadratureError g BM q x) (sourceMass g.source x*E)
        (twistBridgeError q a b j H (pw E W)) (unit p)
        (twistTailError q b) (unit t)
        (twistClassError q b X r s') (unit s'*unit r))
      (chainDen (sourceMass g.source x*E) (unit p) (unit t) (unit s'*unit r)) := by
  intro p K X I z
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
  -- 1. the quadrature against its Dirichlet prefix
  have gap : Γ ⊢[PRAAx] PrimeRemainderMellinStrictRight.gap (scalarAt zM x) (scalarAt BM x) W := by
    ipra_eqSubsts (PrimeRemainderMellinStrictRight.gap (var 0) (var 1) (var 2) : Fm PTm 3)
      with [hZ.eqSymm,hB.eqSymm,.eqRefl W] from point_gap a b j (b*H) b W ha hWb
      using [PrimeRemainderMellinStrictRight.subst_gap]
  have quad := finite_strict_right_dirichlet g pM zM BM R E W x hE hW hR paidE gap zeroOffset hready cover gridPaid
  have step₁ : Γ ⊢[PRAAx] distanceBounded (qmul Cn (sum (nodeBody g pM zM BM) (panels g T x) x))
      (qmul Cn (dirichletSum g pM zM BM T x)) (quadratureError g BM q x) (sourceMass g.source x*E) :=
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
  exact MellinBridgeClassSum.triangle (positive_product _ _ (positive_product _ _ hS1 (unit_positive p)) (unit_positive t)) hSR
    (MellinBridgeClassSum.triangle (positive_product _ _ hS1 (unit_positive p)) (unit_positive t)
      (MellinBridgeClassSum.triangle hS1 (unit_positive p) step₁ step₂) step₃) step₄

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.MellinTwistQuadrature
