import IPRADerivations.AnalyticNumberTheory.GRH.Completion.MellinBridgeSum
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.StageOneOverlapClassSum

/-!
# The untwisted prime Mellin quadrature against the logarithmic derivatives right of one

This module joins the finite prime Mellin quadrature of `PrimeRemainderMellinFiniteDirichlet` to
the class sum right of one of `StageOneOverlapClassSum.class_sum_right`. The point is

  `s = a/b + i·(j − b·H)/b`,   `b < a ≤ 3b`,   `j ≤ 2bH`,   `H ≤ J + 8`,

the Mellin numerator and denominator are `z = mellinPoint a b j (bH) b` and `B = b²`, so
`z/B = −s` and the Mellin atom is `m^{−s}/(s(s−1))`; the atom factor
`I = atomFactor z B = 1/(s(s−1))` (as a Gaussian rational). With `Q` the finite prime Mellin
quadrature `Σ nodeBody` over the panels of the grid `g` at the cutoff `T = E^W`,

  `mellin_against_class_sum`:
  `(count q + 1)·Q` is within `chainNum e₁ d₁ e₂ d₂ e₃ d₃ e₄ d₄ / (d₁d₂d₃d₄)` of

      I · ( Σ_{o < count q} −P_o'/P_o(s)  +  principal Euler prefix at the cutoff X ),

  `X = headCutoff r b`, where the four errors are
  * `e₁/d₁ = (count q+1)·mass·(8B+1)/(sourceMass·E)`: the quadrature against its finite Dirichlet
    prefix (`finite_strict_right_dirichlet`), scaled by `count q + 1`;
  * `e₂/d₂ = T·(binaryLength T·(count q+1))·(B²·(costSum T + 2))/2^p`: the Dirichlet prefix
    against `I` times the class sum cut at `T` (`MellinBridgeSum.dirichlet_against_class`: the
    coefficient identity and the power bridge);
  * `e₃/d₃ = B²·4·rowCap q b·2b/2^t`: the class sum at `T` against the class sum at `X` (both
    cutoffs at least `2^{2b·t}`; `MellinBridgeTail.progression_tail`);
  * `e₄/d₄ = B²·((3·count q)/2^r + 3X·binaryLength X/2^{s'})`: the class sum at `X` against the
    logarithmic derivatives (`class_sum_right`), times `|I| ≤ B²`.

The gap hypothesis of the Mellin quadrature (`Re s ≥ 1 + 1/W`) is derived from `b < a` and
`b ≤ W` (`MellinBridgePower.point_gap`); the raw clock of the weighted phase from the head clock
(`MellinBridgePower.raw_clock_paid`); the separation of `z` and `z + B` from `0` is read off the
`ready` hypothesis of the quadrature.

Not proved here (each is an explicit hypothesis or is absent from the statement):
* the twist: the source of `g` has twist `0`, so `Q` is the quadrature of the untwisted progression
  part `[m ≡ 1 (q)]·Λ(m)`; the quadratic twist `−[m ≡ 1 (q)]·(m|d)·Λ(m)` is not treated;
* the principal column: the principal Euler prefix at `X` is not compared with any analytic object;
* the matching of the Mellin data with the point (`hP`, `hZ`, `hB`, `twist`, `modulus`, `mesh`,
  `horizon`, `hT`, `hWb`) and the inequalities on the cutoffs (`hTt`, `hXt`) are hypotheses;
  the quadrature hypotheses of `finite_strict_right_dirichlet` (`ready`, `covers`, `gridPaid`,
  `zeroOffset`, `paidE`) and the precision inequality `hcol` of `class_sum_right` are hypotheses;
* no bound of `costSum T` (the moduli of the names of the real power and of the phase) against
  `2^p` is derived: `e₂/d₂` is explicit but is not shown to be small.
-/

set_option autoImplicit false
set_option maxHeartbeats 2400000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.MellinBridgeClassSum

open_ipra
open LeanProofs.IPRA.Analysis
open GaussianCoefficientNameBounds (unit unit_positive)
open GaussianGammaEulerHeadShift (shifted)
open GaussianNamedDifferenceQuotient (separated)
open GaussianRationalHorner (qmul qadd positive_product)
open GaussianRationalMetric (bounded distanceBounded)
open GaussianRationalDistanceOrder (distance_congr distance_symmetric distance_triangle_same distance_radius_scale)
open GaussianRationalFiniteSum (sum)
open GaussianRationalRoundedPower (distance_mul_left_one)
open GaussianRootSchedule (binaryLength)
open GaussianDyadicRowTail (cutoff)
open GeneratedExponentTables (count)
open MellinBridgePower (mellinPoint atomFactor atom_factor_bound raw_clock_paid point_gap)
open MellinBridgeSum (costSum dirichlet_against_class)
open MellinBridgeTail (rowCap progression_tail)
open PrimeRemainderComplexFiniteEuler (weightBody weightData)
open PrimeRemainderDyadicLaplaceQuadrature (Grid nodeDen)
open PrimeRemainderEulerCharacterFubini (parameters)
open PrimeRemainderMellinActivePrimitive (primitiveCost)
open PrimeRemainderMellinCutoffKernel (cost)
open PrimeRemainderMellinDirichletPrefix (panels)
open PrimeRemainderMellinFiniteDirichlet (dirichletSum finite_strict_right_dirichlet)
open PrimeRemainderMellinPrimePrimitive (ready mass)
open PrimeRemainderMellinPrimeRows (sourceMass source_mass_positive)
open PrimeRemainderMellinPrimeTranspose (covers nodeBody)
open PrimeWindowTowerCharactersSum (characterSum)
open PrimeWindowTowerOrthogonality (progressionBody)
open PrincipalRightVaryingMomentRetiming (eulerPrefix)
open QuadraticRightBoxGrid (centeredVertex)
open RawCharacterFractionalLogName (characterClock)
open RawCharacterFractionalLogWeight (stride)
open RetainedCharacterColumnCancellation (columnPrecision)
open SignedGammaWindowSelection.Grid (scalarAt)
open StageOneOverlapClassSum (headCutoff headPrecision headClock class_sum_right)
open StageOneOverlapLogDerivative (taylorStage)

variable {n : ℕ} {Γ : List (Fm PTm n)}

/-- The numerator of four chained distances `eᵢ/dᵢ`. -/
def chainNum (e₁ d₁ e₂ d₂ e₃ d₃ e₄ d₄ : PTm n) : PTm n :=
  ((e₁*d₂+e₂*d₁)*d₃+e₃*(d₁*d₂))*d₄+e₄*(d₁*d₂*d₃)

/-- The denominator of four chained distances. -/
def chainDen (d₁ d₂ d₃ d₄ : PTm n) : PTm n := d₁*d₂*d₃*d₄

/-- The quadrature error of `finite_strict_right_dirichlet`, scaled by `count q + 1`. -/
def quadratureError (g : Grid) (BM : PTm 1) (q x : PTm n) : PTm n :=
  succ (count q)*(mass g x*((num 8)*scalarAt BM x+one))

/-- The error of the coefficient identity and the power bridge at the cutoff `T`. -/
def bridgeError (q a b j H T : PTm n) : PTm n :=
  T*((binaryLength T*succ (count q))*((b*b*(b*b))*(costSum T a b j (b*H) b+two)))

/-- The tail error between two cutoffs past `2^{2b·t}`, times `|I| ≤ b⁴`. -/
def tailError (q b : PTm n) : PTm n := (b*b*(b*b))*(num 4*(rowCap q b*stride one b))

/-- The error of `class_sum_right`, times `|I| ≤ b⁴`. -/
def classError (q b X r s' : PTm n) : PTm n :=
  (b*b*(b*b))*((count q*num 3)*unit s'+(X*(binaryLength X*num 3))*unit r)

theorem triangle {z y w A B C D : PTm n} (hB : Γ ⊢[PRAAx] le one B) (hD : Γ ⊢[PRAAx] le one D)
    (h₁ : Γ ⊢[PRAAx] distanceBounded z y A B) (h₂ : Γ ⊢[PRAAx] distanceBounded y w C D) :
    Γ ⊢[PRAAx] distanceBounded z w (A*D+C*B) (B*D) :=
  distance_triangle_same _ _ _ _ _ _ (positive_product _ _ hB hD) (distance_radius_scale hB hD h₁)
    (distance_congr (.eqRefl _) (.eqRefl _) (.eqRefl _) (mul_comm D B) (distance_radius_scale hD hB h₂))

/-- **The untwisted Mellin quadrature against the logarithmic derivatives right of one.** -/
theorem mellin_against_class_sum (g : Grid) (pM zM BM : PTm 1)
    (r q J k a b H j s' R E W x t : PTm n)
    -- the point and the class sum (`class_sum_right`)
    (hq : Γ ⊢[PRAAx] le one q) (hb : Γ ⊢[PRAAx] le one b)
    (ha : Γ ⊢[PRAAx] lt b a) (h3 : Γ ⊢[PRAAx] le a (num 3*b))
    (hj : Γ ⊢[PRAAx] le j (two*(b*H))) (hH : Γ ⊢[PRAAx] le H (J+num 8))
    (hk : Γ ⊢[PRAAx] le (taylorStage r q J b) k)
    (hcol : Γ ⊢[PRAAx] le (columnPrecision q s') (headPrecision r b))
    -- the Mellin quadrature (`finite_strict_right_dirichlet`)
    (hE : Γ ⊢[PRAAx] le one E) (hW : Γ ⊢[PRAAx] le one W) (hR : Γ ⊢[PRAAx] le one R)
    (paidE : Γ ⊢[PRAAx] le E (unit (scalarAt pM x)))
    (zeroOffset : Γ ⊢[PRAAx] scalarAt g.offset x ≐ zero)
    (hready : Γ ⊢[PRAAx] ready g pM zM BM R (pw E W) (panels g (pw E W) x) x)
    (cover : Γ ⊢[PRAAx] covers g (panels g (pw E W) x) x)
    (gridPaid : Γ ⊢[PRAAx] le (E*(primitiveCost R (scalarAt BM x) (pw E W)+cost (scalarAt BM x) (pw E W)))
      (nodeDen g x))
    -- matching the Mellin data with the point and the class sum
    (hP : Γ ⊢[PRAAx] scalarAt pM x ≐ headPrecision r b)
    (hZ : Γ ⊢[PRAAx] scalarAt zM x ≐ mellinPoint a b j (b*H) b)
    (hB : Γ ⊢[PRAAx] scalarAt BM x ≐ b*b)
    (hWb : Γ ⊢[PRAAx] le b W)
    (twist : Γ ⊢[PRAAx] scalarAt g.source.twist x ≐ zero)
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
    Γ ⊢[PRAAx] distanceBounded
      (qmul (StandardGaussianFiniteFolds.naturalPoint (succ (count q)))
        (sum (nodeBody g pM zM BM) (panels g (pw E W) x) x))
      (qmul I (qadd (characterSum q J k (centeredVertex J b H a j)) (eulerPrefix q p K p a b j (b*H) b X zero)))
      (chainNum (quadratureError g BM q x) (sourceMass g.source x*E)
        (bridgeError q a b j H (pw E W)) (unit p)
        (tailError q b) (unit t)
        (classError q b X r s') (unit r*unit s'))
      (chainDen (sourceMass g.source x*E) (unit p) (unit t) (unit r*unit s')) := by
  intro p K X I
  let T := pw E W
  let Cn := StandardGaussianFiniteFolds.naturalPoint (succ (count q))
  let z := mellinPoint a b j (b*H) b
  let P := parameters q (characterClock p) (weightData p K p a b j (b*H) b)
  have hS1 : Γ ⊢[PRAAx] le one (sourceMass g.source x*E) := positive_product _ _ (source_mass_positive _ x) hE
  have hRS : Γ ⊢[PRAAx] le one (unit r*unit s') := positive_product _ _ (unit_positive r) (unit_positive s')
  -- separation of the Mellin point, from the quadrature
  have sep : Γ ⊢[PRAAx] separated z (b*b) := by
    ipra_eqSubsts (separated (var 0) (var 1) : Fm PTm 2) with [hZ,hB] from hready.andE₁
      using [GaussianNamedDifferenceQuotient.subst_separated]
  have sep' : Γ ⊢[PRAAx] separated (shifted z (b*b)) (b*b) := by
    ipra_eqSubsts (separated (shifted (var 0) (var 1)) (var 1) : Fm PTm 2) with [hZ,hB] from hready.andE₂.andE₁
      using [GaussianNamedDifferenceQuotient.subst_separated,GaussianGammaEulerHeadShift.subst_shifted]
  have Ibound : Γ ⊢[PRAAx] bounded I (b*b*(b*b)) one := atom_factor_bound z (b*b) sep sep'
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
  -- 2. the Dirichlet prefix against the class sum at T
  have hX1 : Γ ⊢[PRAAx] le one X := le_trans (unit_positive _) hXt
  have step₂ : Γ ⊢[PRAAx] distanceBounded (qmul Cn (dirichletSum g pM zM BM T x)) (qmul I (sum (progressionBody weightBody) T P))
      (bridgeError q a b j H T) (unit p) :=
    dirichlet_against_class g pM zM BM q (characterClock p) p K p a b j (b*H) b T x hq hb hb hP hZ hB
      twist modulus mesh horizon hT (raw_clock_paid X p a b j (b*H) b hX1) sep sep'
  -- 3. the tail between the cutoffs T and X
  have h7 : Γ ⊢[PRAAx] le (num 7) p := le_add_right _ _
  have step₃ : Γ ⊢[PRAAx] distanceBounded (qmul I (sum (progressionBody weightBody) T P))
      (qmul I (sum (progressionBody weightBody) X P)) (tailError q b) (unit t) :=
    distance_mul_left_one (unit_positive t) Ibound
      (progression_tail q (characterClock p) p K p a b j (b*H) b T X t hb ha h7 hb hTt hXt)
  -- 4. the class sum at X against the logarithmic derivatives
  have cs : Γ ⊢[PRAAx] distanceBounded
      (qadd (characterSum q J k (centeredVertex J b H a j)) (eulerPrefix q p K p a b j (b*H) b X zero))
      (sum (progressionBody weightBody) X P)
      ((count q*num 3)*unit s'+(X*(binaryLength X*num 3))*unit r) (unit r*unit s') :=
    class_sum_right r q J k a b H j s' hq hb ha h3 hj hH hk hcol
  have step₄ : Γ ⊢[PRAAx] distanceBounded (qmul I (sum (progressionBody weightBody) X P))
      (qmul I (qadd (characterSum q J k (centeredVertex J b H a j)) (eulerPrefix q p K p a b j (b*H) b X zero)))
      (classError q b X r s') (unit r*unit s') :=
    distance_symmetric _ _ _ _ hRS (distance_mul_left_one hRS Ibound cs)
  exact triangle (positive_product _ _ (positive_product _ _ hS1 (unit_positive p)) (unit_positive t)) hRS
    (triangle (positive_product _ _ hS1 (unit_positive p)) (unit_positive t)
      (triangle hS1 (unit_positive p) step₁ step₂) step₃) step₄

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.MellinBridgeClassSum
