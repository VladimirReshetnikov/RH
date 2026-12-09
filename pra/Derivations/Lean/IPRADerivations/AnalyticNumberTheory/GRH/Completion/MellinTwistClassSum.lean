import IPRADerivations.AnalyticNumberTheory.GRH.Completion.MellinTwistColumns

/-!
# The twisted class sum right of one through the logarithmic derivatives

The residue sum `Σ_{t ≤ X} w(t)·residueValue q d t` with
`residueValue q d t = (count q+1)·[t ≡ 1 (q)]·(1 − (t|d))` is the class sum that the twisted
Mellin quadrature produces (`MellinTwistBridge`). This module compares it with the Taylor
logarithmic derivatives of the characters of level `q` and of their quadratic twists at level `q·d`,
on the common schedule of `StageOneOverlapClassSum` (`X = headCutoff r b`,
`p = headPrecision r b`, the character clock `characterClock p`), at the points right of one
`s = a/b + i·(j − b·H)/b`, `b < a ≤ 3b`, `j ≤ 2bH`, `H ≤ J + 8`.

* `residue_against_signed`: for `X ≤ 2^B`, the residue sum is within
  `X·(3B)·(count q+1)·(twistCost+2)/2^s` of the signed character sum
  `Σ_{t ≤ X} w(t)·signedColumn q d c t` (`PrimeRemainderDirectTwistedColumn.signed_column_comparison`
  termwise; `d` an odd prime coprime to `q`, and the character clock `c` above the twist and
  column floors of `s`).
* `residue_against_model`: the residue sum is within

      (X·(3·binaryLength X)·(count q+1)·(twistCost+2)·2^r + (6·count q + 3)·2^s) / (2^s·2^r)

  of `twistedModel q d J k z (principal prefix)` (`MellinTwistColumns`): the signed sum is the
  paired column sum (`PrimeRemainderDirectTwistedFubini.character_first_eq`), and the paired
  columns are compared with the logarithmic derivatives in `MellinTwistColumns.signed_against_model`.

The hypotheses on `s` are `twistPhaseClock d s ≤ headPrecision r b` and
`relativeColumnPrecision q s ≤ headPrecision r b`: explicit inequalities between terms, as the
hypothesis `hcol` of `class_sum_right`; this module does not derive them.
-/

set_option autoImplicit false
set_option maxHeartbeats 1600000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.MellinTwistClassSum

open_ipra
open LeanProofs.IPRA.Analysis
open CharacterRootPhaseCutoffs (phasePrecisionFloor)
open CorrectedCharacterScheduledTail (weight_bounded_three)
open GaussianCoefficientNameBounds (unit unit_positive)
open GaussianRationalDistanceOrder (distance_congr distance_symmetric)
open GaussianRationalFiniteSum (sum)
open GaussianRationalFubini (columnFirst)
open GaussianRationalHorner (qmul)
open GaussianRationalMetric (bounded distanceBounded)
open GaussianRationalReciprocal (bounded_product bound_congr)
open GaussianRationalRoundedPower (distance_mul_left_one)
open GaussianRationalSyntheticDivision (qmul_congr)
open GaussianRootSchedule (binaryLength binary_length_correct)
open GeneratedExponentTables (count)
open MellinBridgeClassSum (triangle)
open MellinTwistCoefficient (residueValue residueBody residue_at)
open MellinTwistColumns (twistedModel signed_against_model)
open PrimeRemainderComplexFiniteEuler (weightBody weightData weight_at entryWeight)
open PrimeRemainderDirectTwistedColumn (signedColumn twistCost signed_column_comparison)
open PrimeRemainderDirectTwistedFubini (matrix parameters weightedBody weighted_at character_first_eq)
open PrimeRemainderLegendreSampleReadback (twistPhaseClock)
open PrimeWindowTowerCharactersPointwise (counterexample sum_distance_of_counterexample)
open PrincipalRightVaryingMomentRetiming (eulerPrefix)
open QuadraticRightBoxGrid (centeredVertex)
open RawCharacterFractionalLogName (characterClock)
open RetainedCharacterColumnCancellation (relativeColumnPrecision)
open RetainedPrimePowerConvolution (log_weight_bound)
open StageOneOverlapClassSum (headCutoff headPrecision headClock)
open StageOneOverlapLogDerivative (taylorStage)

variable {n : ℕ} {Γ : List (Fm PTm n)}

/-- The error numerator of the residue sum against the signed character sum. -/
def signedError (q X : PTm n) : PTm n :=
  X*((binaryLength X*num 3)*(succ (count q)*(twistCost+two)))

/-- The error numerator of the paired columns against the logarithmic derivatives. -/
def columnError (q : PTm n) : PTm n := count q*(num 3+num 3)+(zero+num 3)

/-- **Residue sum against the signed character sum.** -/
theorem residue_against_signed (q d c l K p a b u v den X s B : PTm n)
    (hq : Γ ⊢[PRAAx] le one q) (hd : Γ ⊢[PRAAx] Primes.prime d)
    (ho : Γ ⊢[PRAAx] par d ≐ one) (hc : Γ ⊢[PRAAx] gcd q d ≐ one)
    (hden : Γ ⊢[PRAAx] le one den) (hX : Γ ⊢[PRAAx] le X (unit B))
    (hp : Γ ⊢[PRAAx] le (twistPhaseClock d s) c)
    (hr : Γ ⊢[PRAAx] le (phasePrecisionFloor (relativeColumnPrecision q s)) c) :
    let P := parameters q d c (weightData l K p a b u v den)
    Γ ⊢[PRAAx] distanceBounded (sum (residueBody weightBody) X P) (sum (weightedBody weightBody) X P)
      (X*((B*num 3)*(succ (count q)*(twistCost+two)))) (pw two s) := by
  intro P
  let x := weightData l K p a b u v den
  let f := residueBody weightBody
  let g := weightedBody weightBody
  let A := (B*num 3)*(succ (count q)*(twistCost+two))
  have hS : Γ ⊢[PRAAx] le one (pw two s) := unit_positive s
  refine sum_distance_of_counterexample f g X P P A (pw two s) hS ?_
  let w := counterexample f g X P P A (pw two s)
  let Δ := lt w X :: Γ
  have hw : Δ ⊢[PRAAx] lt w X := Prf.hyp0
  have lw := log_weight_bound l (succ w) B (le_trans hw hX.wk)
  have ph := weight_bounded_three (Γ := Δ) K p a b u v den w hden.wk
  have caps : Δ ⊢[PRAAx] bounded (entryWeight l K p a b u v den (succ w)) (B*num 3) one :=
    bound_congr (.eqRefl _) (.eqRefl _) (one_mul one)
      (bounded_product _ _ _ _ _ _ (le_refl one) (le_refl one) lw ph)
  have coeff := signed_column_comparison (Γ := Δ) q d c (succ w) s (Common.one_le_succ w) hq.wk hd.wk ho.wk hc.wk hp.wk hr.wk
  have near : Δ ⊢[PRAAx] distanceBounded (residueValue q d (succ w)) (signedColumn q d c (succ w))
      (succ (count q)*(twistCost+two)) (pw two s) :=
    distance_symmetric _ _ _ _ hS.wk coeff
  have readL : Δ ⊢[PRAAx] inst2 f w P ≐ qmul (entryWeight l K p a b u v den (succ w)) (residueValue q d (succ w)) :=
    (residue_at weightBody q d c x w).eqTrans (qmul_congr (weight_at l K p a b u v den w) (.eqRefl _))
  have readR : Δ ⊢[PRAAx] inst2 g w P ≐ qmul (entryWeight l K p a b u v den (succ w)) (signedColumn q d c (succ w)) :=
    (weighted_at weightBody q d c x w).eqTrans (qmul_congr (weight_at l K p a b u v den w) (.eqRefl _))
  exact distance_congr readL.eqSymm readR.eqSymm (.eqRefl _) (.eqRefl _) (distance_mul_left_one hS.wk caps near)

/-- **The twisted class sum right of one.** -/
theorem residue_against_model (r q d J k a b H j s : PTm n)
    (hq : Γ ⊢[PRAAx] le one q) (hd : Γ ⊢[PRAAx] Primes.prime d)
    (ho : Γ ⊢[PRAAx] par d ≐ one) (hc : Γ ⊢[PRAAx] gcd q d ≐ one)
    (hb : Γ ⊢[PRAAx] le one b)
    (ha : Γ ⊢[PRAAx] lt b a) (h3 : Γ ⊢[PRAAx] le a (num 3*b))
    (hj : Γ ⊢[PRAAx] le j (two*(b*H))) (hH : Γ ⊢[PRAAx] le H (J+num 8))
    (hk : Γ ⊢[PRAAx] le (taylorStage r q J b) k)
    (hk' : Γ ⊢[PRAAx] le (taylorStage r (q*d) J b) k)
    (htw : Γ ⊢[PRAAx] le (twistPhaseClock d s) (headPrecision r b))
    (hrel : Γ ⊢[PRAAx] le (relativeColumnPrecision q s) (headPrecision r b)) :
    let p := headPrecision r b
    let K := headClock r a b j (b*H) b
    let X := headCutoff r b
    let z := centeredVertex J b H a j
    Γ ⊢[PRAAx] distanceBounded
      (sum (residueBody weightBody) X (parameters q d (characterClock p) (weightData p K p a b j (b*H) b)))
      (twistedModel q d J k z (eulerPrefix q p K p a b j (b*H) b X zero))
      (signedError q X*unit r+columnError q*unit s) (unit s*unit r) := by
  intro p K X z
  let c := characterClock p
  let x := weightData p K p a b j (b*H) b
  have c1 : Γ ⊢[PRAAx] le (twistPhaseClock d s) c := le_trans htw (le_trans (le_add_right _ _) (le_add_left _ _))
  have c2 : Γ ⊢[PRAAx] le (phasePrecisionFloor (relativeColumnPrecision q s)) c :=
    le_trans (add_le_add_right _ hrel) (le_add_left _ _)
  have step₁ := residue_against_signed q d c p K p a b j (b*H) b X s (binaryLength X) hq hd ho hc hb
    (binary_length_correct X).andE₁ c1 c2
  have step₂ := distance_congr (character_first_eq weightBody q d c X x) (.eqRefl _) (.eqRefl _) (.eqRefl _)
    (signed_against_model r q d J k a b H j hq hd ho hc hb ha h3 hj hH hk hk')
  exact MellinBridgeClassSum.triangle (unit_positive s) (unit_positive r) step₁ step₂

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.MellinTwistClassSum
