import IPRADerivations.AnalyticNumberTheory.GRH.Completion.MellinTwistModel

/-!
# The principal column right of one: the principal Euler prefix against its name

The class sums of `MellinBridgeClassSum` and `MellinTwistQuadrature` keep the principal Euler
prefix `eulerPrefix q p K p a b j (bH) b X zero = Σ_{t ≤ X, gcd(t,q)=1} Λ(t)·t^{-s}` at the
common cutoff `X = headCutoff r b` and clocks `p = headPrecision r b`, `K = headClock r a b j (bH) b`.
The object-level principal logarithmic derivative right of one is the primitive-recursive name of
the ordinary principal Euler moment of `PrincipalRightVaryingMomentName`:

  `principalName q a b j H s = nameF_s(q, a, b, j, bH, b, 0)`,

a Cauchy name (precision `s`) of `−L'/L(s, χ₀) = Σ_{gcd(t,q)=1} Λ(t)·t^{-s}` at
`s = a/b + i·(j − bH)/b`, for every `b < a` and every ordinate (no restriction `H ≤ 8`, no disk
about `1`: the series converges absolutely for `Re s ≥ 1 + 1/b`, and the pole at `1` is outside
the region). In the twisted quadrature the twist `χ₀·(·|d)` of the principal character is a
nonprincipal character of level `q·d` and is already among the logarithmic derivatives, so there
is no twisted principal column.

* `principal_prefix_against_name`: the principal prefix on the common schedule is within `1/2^{r₀}`
  of `principalName q a b j H s`, for `r₀ ≤ s`, provided
  `momentCutoff r₀ b 0 ≤ headCutoff r b` and `momentClock r₀ b 0 ≤ headPrecision r b`
  (`PrincipalRightVaryingMomentName.prefix_against_name`; the root clock condition follows from
  `headPrecision r b ≤ headClock …`).
* `mellin_against_class_sum_named`: `MellinBridgeClassSum.mellin_against_class_sum` with the
  principal prefix replaced by its name: `(count q + 1)·Q ≈ I·(Σ_o −P_o'/P_o(s) + principalName)`.
* `mellin_against_twisted_named`: `MellinTwistModel.mellin_against_twisted_split` with the
  principal prefix replaced by its name:
  `(count q + 1)·Q_d ≈ I·(Σ_o −P_o'/P_o(s) + principalName − Σ_{o ≤ count q} −P_{e_o}'/P_{e_o}(s))`.

Not proved here: the two schedule inequalities `hXm : momentCutoff r₀ b 0 ≤ headCutoff r b` and
`hlm : momentClock r₀ b 0 ≤ headPrecision r b` are explicit hypotheses (both sides are explicit
terms; the schedules of `RetainedEulerQuotientSchedule` and `PrincipalRightVaryingMomentName` are
unrelated definitions, and this module does not compare them). The name is not compared with the
Taylor model `principalModel` of `PrimeWindowTowerPrincipalColumn` (that comparison exists only in
a disk about `1`, `principal_column_at_vertex`).
-/

set_option autoImplicit false
set_option maxHeartbeats 2400000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.MellinTwistPrincipal

open_ipra
open LeanProofs.IPRA.Analysis
open GaussianCoefficientNameBounds (unit unit_positive)
open GaussianFastValueCut (distance_difference_same)
open GaussianGammaEulerHeadShift (shifted)
open GaussianNamedDifferenceQuotient (separated)
open GaussianRationalDistanceOrder (distance_congr)
open GaussianRationalFiniteSum (sum)
open GaussianRationalHorner (qadd qmul positive_product)
open GaussianRationalMetric (bounded distanceBounded qsub)
open GaussianRationalPowerDifference (distance_refl_zero)
open GaussianRationalRoundedPower (distance_mul_left_one)
open GaussianDyadicRowTail (cutoff)
open GeneratedExponentTables (count)
open MellinBridgeClassSum (chainNum chainDen quadratureError bridgeError tailError classError
  mellin_against_class_sum)
open MellinBridgePower (mellinPoint atomFactor atom_factor_bound)
open MellinTwistModel (twistedCharacterSum mellin_against_twisted_split)
open MellinTwistQuadrature (twistBridgeError twistTailError twistClassError)
open PrimeRemainderDyadicLaplaceQuadrature (Grid nodeDen)
open PrimeRemainderLegendreSampleReadback (twistPhaseClock)
open PrimeRemainderMellinActivePrimitive (primitiveCost)
open PrimeRemainderMellinCutoffKernel (cost)
open PrimeRemainderMellinDirichletPrefix (panels)
open PrimeRemainderMellinPrimePrimitive (ready)
open PrimeRemainderMellinPrimeRows (sourceMass)
open PrimeRemainderMellinPrimeTranspose (covers nodeBody)
open PrimeWindowTowerCharactersSum (characterSum)
open PrincipalRightVaryingMomentName (momentCutoff momentClock nameF input prefix_against_name)
open PrincipalRightVaryingMomentRetiming (eulerPrefix)
open QuadraticRightBoxGrid (centeredVertex)
open RawCharacterFractionalLogWeight (stride)
open RetainedCharacterColumnCancellation (columnPrecision relativeColumnPrecision)
open SignedGammaWindowSelection.Grid (scalarAt)
open StageOneOverlapClassSum (headCutoff headPrecision headClock)
open StageOneOverlapLogDerivative (taylorStage)

variable {n : ℕ} {Γ : List (Fm PTm n)}

/-- The name at precision `s` of `−L'/L(s, χ₀) = Σ_{gcd(t,q)=1} Λ(t)·t^{-s}` at
`s = a/b + i·(j − bH)/b`. -/
def principalName (q a b j H s : PTm n) : PTm n := ap2 nameF s (input q a b j (b*H) b zero)

/-- **The principal column right of one.** -/
theorem principal_prefix_against_name (r r₀ s q a b H j : PTm n)
    (hb : Γ ⊢[PRAAx] le one b) (ha : Γ ⊢[PRAAx] lt b a) (hrs : Γ ⊢[PRAAx] le r₀ s)
    (hXm : Γ ⊢[PRAAx] le (momentCutoff r₀ b zero) (headCutoff r b))
    (hlm : Γ ⊢[PRAAx] le (momentClock r₀ b zero) (headPrecision r b)) :
    let p := headPrecision r b
    let K := headClock r a b j (b*H) b
    let X := headCutoff r b
    Γ ⊢[PRAAx] distanceBounded (eulerPrefix q p K p a b j (b*H) b X zero) (principalName q a b j H s)
      one (unit r₀) := by
  intro p K X
  have floor : Γ ⊢[PRAAx] le p K := RetainedVaryingEulerCutoffClock.clock_accepts_floor X p p a b j (b*H) b
  exact prefix_against_name r₀ s q p K p a b j (b*H) b X zero hb ha hb hrs hXm hlm (le_trans hlm floor) hlm

/-- The atom factor of a separated Mellin point is bounded by `b⁴`. -/
private theorem atom_bound (g : Grid) (pM zM BM : PTm 1) (R T Pn x a b j H : PTm n)
    (hready : Γ ⊢[PRAAx] ready g pM zM BM R T Pn x)
    (hZ : Γ ⊢[PRAAx] scalarAt zM x ≐ mellinPoint a b j (b*H) b)
    (hB : Γ ⊢[PRAAx] scalarAt BM x ≐ b*b) :
    Γ ⊢[PRAAx] bounded (atomFactor (mellinPoint a b j (b*H) b) (b*b)) (b*b*(b*b)) one := by
  have sep : Γ ⊢[PRAAx] separated (mellinPoint a b j (b*H) b) (b*b) := by
    ipra_eqSubsts (separated (var 0) (var 1) : Fm PTm 2) with [hZ,hB] from hready.andE₁
      using [GaussianNamedDifferenceQuotient.subst_separated]
  have sep' : Γ ⊢[PRAAx] separated (shifted (mellinPoint a b j (b*H) b) (b*b)) (b*b) := by
    ipra_eqSubsts (separated (shifted (var 0) (var 1)) (var 1) : Fm PTm 2) with [hZ,hB] from hready.andE₂.andE₁
      using [GaussianNamedDifferenceQuotient.subst_separated,GaussianGammaEulerHeadShift.subst_shifted]
  exact atom_factor_bound _ (b*b) sep sep'

/-- **The untwisted Mellin quadrature against the logarithmic derivatives and the principal
name.** -/
theorem mellin_against_class_sum_named (g : Grid) (pM zM BM : PTm 1)
    (r r₀ s₀ q J k a b H j s' R E W x t : PTm n)
    (hq : Γ ⊢[PRAAx] le one q) (hb : Γ ⊢[PRAAx] le one b)
    (ha : Γ ⊢[PRAAx] lt b a) (h3 : Γ ⊢[PRAAx] le a (num 3*b))
    (hj : Γ ⊢[PRAAx] le j (two*(b*H))) (hH : Γ ⊢[PRAAx] le H (J+num 8))
    (hk : Γ ⊢[PRAAx] le (taylorStage r q J b) k)
    (hcol : Γ ⊢[PRAAx] le (columnPrecision q s') (headPrecision r b))
    (hrs : Γ ⊢[PRAAx] le r₀ s₀)
    (hXm : Γ ⊢[PRAAx] le (momentCutoff r₀ b zero) (headCutoff r b))
    (hlm : Γ ⊢[PRAAx] le (momentClock r₀ b zero) (headPrecision r b))
    (hE : Γ ⊢[PRAAx] le one E) (hW : Γ ⊢[PRAAx] le one W) (hR : Γ ⊢[PRAAx] le one R)
    (paidE : Γ ⊢[PRAAx] le E (unit (scalarAt pM x)))
    (zeroOffset : Γ ⊢[PRAAx] scalarAt g.offset x ≐ zero)
    (hready : Γ ⊢[PRAAx] ready g pM zM BM R (pw E W) (panels g (pw E W) x) x)
    (cover : Γ ⊢[PRAAx] covers g (panels g (pw E W) x) x)
    (gridPaid : Γ ⊢[PRAAx] le (E*(primitiveCost R (scalarAt BM x) (pw E W)+cost (scalarAt BM x) (pw E W)))
      (nodeDen g x))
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
    (hTt : Γ ⊢[PRAAx] le (cutoff (stride one b) t) (pw E W))
    (hXt : Γ ⊢[PRAAx] le (cutoff (stride one b) t) (headCutoff r b)) :
    let p := headPrecision r b
    let X := headCutoff r b
    let I := atomFactor (mellinPoint a b j (b*H) b) (b*b)
    let z := centeredVertex J b H a j
    let e := chainNum (quadratureError g BM q x) (sourceMass g.source x*E)
        (bridgeError q a b j H (pw E W)) (unit p) (tailError q b) (unit t)
        (classError q b X r s') (unit r*unit s')
    let D := chainDen (sourceMass g.source x*E) (unit p) (unit t) (unit r*unit s')
    Γ ⊢[PRAAx] distanceBounded
      (qmul (StandardGaussianFiniteFolds.naturalPoint (succ (count q)))
        (sum (nodeBody g pM zM BM) (panels g (pw E W) x) x))
      (qmul I (qadd (characterSum q J k z) (principalName q a b j H s₀)))
      (e*unit r₀+((b*b*(b*b))*(zero+one))*D) (D*unit r₀) := by
  intro p X I z e D
  let K := headClock r a b j (b*H) b
  have main := mellin_against_class_sum g pM zM BM r q J k a b H j s' R E W x t hq hb ha h3 hj hH hk hcol
    hE hW hR paidE zeroOffset hready cover gridPaid hP hZ hB hWb twist modulus mesh horizon hT hTt hXt
  have hU : Γ ⊢[PRAAx] le one (unit r₀) := unit_positive r₀
  have prin := principal_prefix_against_name r r₀ s₀ q a b H j hb ha hrs hXm hlm
  have pair := GaussianNameArithmetic.sum_distance _ _ _ _ _ _ _ hU (distance_refl_zero (characterSum q J k z) _ hU) prin
  have scaled := distance_mul_left_one hU (atom_bound g pM zM BM R (pw E W) (panels g (pw E W) x) x a b j H hready hZ hB)
    pair
  have hD : Γ ⊢[PRAAx] le one D :=
    positive_product _ _ (positive_product _ _ (positive_product _ _
      (positive_product _ _ (PrimeRemainderMellinPrimeRows.source_mass_positive _ x) hE) (unit_positive _))
      (unit_positive _)) (positive_product _ _ (unit_positive _) (unit_positive _))
  exact MellinBridgeClassSum.triangle hD hU main scaled

/-- **The twisted Mellin quadrature against the logarithmic derivatives and the principal name.** -/
theorem mellin_against_twisted_named (g : Grid) (pM zM BM : PTm 1)
    (r r₀ s₀ q d J k a b H j s' R E W x t : PTm n)
    (hq : Γ ⊢[PRAAx] le one q) (hd : Γ ⊢[PRAAx] Primes.prime d)
    (ho : Γ ⊢[PRAAx] par d ≐ one) (hc : Γ ⊢[PRAAx] gcd q d ≐ one)
    (hb : Γ ⊢[PRAAx] le one b)
    (ha : Γ ⊢[PRAAx] lt b a) (h3 : Γ ⊢[PRAAx] le a (num 3*b))
    (hj : Γ ⊢[PRAAx] le j (two*(b*H))) (hH : Γ ⊢[PRAAx] le H (J+num 8))
    (hk : Γ ⊢[PRAAx] le (taylorStage r q J b) k)
    (hk' : Γ ⊢[PRAAx] le (taylorStage r (q*d) J b) k)
    (htw : Γ ⊢[PRAAx] le (twistPhaseClock d s') (headPrecision r b))
    (hrel : Γ ⊢[PRAAx] le (relativeColumnPrecision q s') (headPrecision r b))
    (hrs : Γ ⊢[PRAAx] le r₀ s₀)
    (hXm : Γ ⊢[PRAAx] le (momentCutoff r₀ b zero) (headCutoff r b))
    (hlm : Γ ⊢[PRAAx] le (momentClock r₀ b zero) (headPrecision r b))
    (hE : Γ ⊢[PRAAx] le one E) (hW : Γ ⊢[PRAAx] le one W) (hR : Γ ⊢[PRAAx] le one R)
    (paidE : Γ ⊢[PRAAx] le E (unit (scalarAt pM x)))
    (zeroOffset : Γ ⊢[PRAAx] scalarAt g.offset x ≐ zero)
    (hready : Γ ⊢[PRAAx] ready g pM zM BM R (pw E W) (panels g (pw E W) x) x)
    (cover : Γ ⊢[PRAAx] covers g (panels g (pw E W) x) x)
    (gridPaid : Γ ⊢[PRAAx] le (E*(primitiveCost R (scalarAt BM x) (pw E W)+cost (scalarAt BM x) (pw E W)))
      (nodeDen g x))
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
    (hTt : Γ ⊢[PRAAx] le (cutoff (stride one b) t) (pw E W))
    (hXt : Γ ⊢[PRAAx] le (cutoff (stride one b) t) (headCutoff r b)) :
    let p := headPrecision r b
    let X := headCutoff r b
    let I := atomFactor (mellinPoint a b j (b*H) b) (b*b)
    let z := centeredVertex J b H a j
    let e := chainNum (quadratureError g BM q x) (sourceMass g.source x*E)
        (twistBridgeError q a b j H (pw E W)) (unit p) (twistTailError q b) (unit t)
        (twistClassError q b X r s') (unit s'*unit r)
    let D := chainDen (sourceMass g.source x*E) (unit p) (unit t) (unit s'*unit r)
    Γ ⊢[PRAAx] distanceBounded
      (qmul (StandardGaussianFiniteFolds.naturalPoint (succ (count q)))
        (sum (nodeBody g pM zM BM) (panels g (pw E W) x) x))
      (qmul I (qsub (qadd (characterSum q J k z) (principalName q a b j H s₀)) (twistedCharacterSum q d J k z)))
      (e*unit r₀+((b*b*(b*b))*((zero+one)+zero))*D) (D*unit r₀) := by
  intro p X I z e D
  have main := mellin_against_twisted_split g pM zM BM r q d J k a b H j s' R E W x t hq hd ho hc hb ha h3 hj hH
    hk hk' htw hrel hE hW hR paidE zeroOffset hready cover gridPaid hP hZ hB hWb twist modulus mesh horizon hT hTt hXt
  have hU : Γ ⊢[PRAAx] le one (unit r₀) := unit_positive r₀
  let cs := characterSum q J k z
  let tw := twistedCharacterSum q d J k z
  have prin := principal_prefix_against_name r r₀ s₀ q a b H j hb ha hrs hXm hlm
  have pair := GaussianNameArithmetic.sum_distance _ _ _ _ _ _ _ hU (distance_refl_zero cs _ hU) prin
  have diff := distance_difference_same _ _ _ _ _ _ _ hU pair (distance_refl_zero tw _ hU)
  have scaled := distance_mul_left_one hU (atom_bound g pM zM BM R (pw E W) (panels g (pw E W) x) x a b j H hready hZ hB)
    diff
  have hD : Γ ⊢[PRAAx] le one D :=
    positive_product _ _ (positive_product _ _ (positive_product _ _
      (positive_product _ _ (PrimeRemainderMellinPrimeRows.source_mass_positive _ x) hE) (unit_positive _))
      (unit_positive _)) (positive_product _ _ (unit_positive _) (unit_positive _))
  exact MellinBridgeClassSum.triangle hD hU main scaled

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.MellinTwistPrincipal
