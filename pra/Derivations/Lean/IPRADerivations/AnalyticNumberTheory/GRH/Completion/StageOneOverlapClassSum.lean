import IPRADerivations.AnalyticNumberTheory.GRH.Completion.StageOneOverlapLogDerivative
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.PrimeWindowTowerCharactersSum

/-!
# The class sum right of one through the Taylor logarithmic derivatives of the characters

`PrimeWindowTowerCharactersSum.class_sum_near_one` expresses the von Mangoldt sum over the class
one modulo `q` through the Taylor logarithmic derivatives of the characters at points in a small
disk about `1`. This module does the same at the complex points right of one of
`StageOneOverlapLogDerivative`,

  `s = a/b + i·(j − b·H)/b`,   `b < a ≤ 3b`,   `j ≤ 2·b·H`,   `H ≤ J + 8`,

for an arbitrary level `q ≥ 1`, with one cutoff `X = headCutoff r b` and one set of clocks
(`headPrecision r b`, `headClock r a b …`, `characterClock (headPrecision r b)`) shared by all
characters: they depend on the requested precision `r`, the denominator `b` and (for the root
clock) on the point, but not on the character ordinal.

* `euler_head_against_log_derivative`: for a nonprincipal ordinal `o < count q` and every stage
  `k ≥ taylorStage r q J b`, the finite Euler head `Σ_{t ≤ X} Λ(t)·χ_o(t)·t^{-s}` is within
  `3/2^r` of `−P_o'/P_o(s)` (`PrimeWindowTowerCharactersSum.logDerivative`), the negative
  logarithmic derivative of the retained Taylor table of `o`.
* `heads_against_log_derivatives`: summed over the ordinals, the error is `3·count q/2^r`.
* `class_sum_right`: `(count q + 1)·Σ_{t ≤ X, t ≡ 1 (q)} Λ(t)·t^{-s}` (the sampled class sum
  `sum (progressionBody weightBody) X …`) is within

      (3·count q)/2^r + 3·X·binaryLength X/2^{s'}

  of `Σ_{o < count q} −P_o'/P_o(s)` plus the principal Euler prefix at the same cutoff, for every
  `s'` with `columnPrecision q s' ≤ headPrecision r b`.

Not proved here: the hypothesis `columnPrecision q s' ≤ headPrecision r b` of `class_sum_right` is
an explicit inequality between terms (it holds once `r` is large relative to the level `q`, since
`headPrecision r b ≥ r`, but this module does not derive it); and the principal prefix is not
compared with any analytic object.
-/

set_option autoImplicit false
set_option maxHeartbeats 1200000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.StageOneOverlapClassSum

open_ipra
open LeanProofs.IPRA.Analysis
open CharacterRootPhaseCutoffs (phasePrecisionFloor)
open GeneratedExponentTables (count)
open GaussianCoefficientNameBounds (unit unit_positive)
open GaussianExponentialReference (unit_monotone)
open GaussianInverseBinomialRows (negative_product)
open GaussianRationalDistanceOrder (distance_congr distance_radius_mono distance_radius_scale distance_symmetric
  distance_triangle_same)
open GaussianRationalFiniteSum (sum)
open GaussianRationalFubini (columnSumBody columnFirst column_sum_at)
open GaussianRationalHorner (positive_product qadd)
open GaussianRationalMetric (distanceBounded qnegative)
open GaussianRationalPowerDifference (distance_refl_zero)
open GaussianRationalQuotientPerturbation (quotient)
open GaussianRootSchedule (binaryLength binary_length_correct)
open QuadraticRightBoxGrid (centeredVertex)
open RawCharacterFractionalLogName (characterClock data nameF source)
open RetainedCharacterColumnCancellation (columnPrecision)
open RetainedEulerFixedGapQuotientBudget (costCap cost_le_cap)
open RetainedEulerLogarithmicDerivative (cost quotientData quotientF sampled_quotient)
open RetainedMobiusRightStripLower (denominatorLinear)
open RetainedVaryingEulerCutoffClock (cutoffClock)
open RetainedVaryingEulerProduct (eulerHead)
open PrincipalRightVaryingMomentRetiming (eulerPrefix)
open PrimeRemainderEulerCharacterFubini (parameters matrix)
open PrimeRemainderComplexFiniteEuler (weightData weightBody)
open PrimeWindowTowerCharactersPointwise (counterexample sum_distance_of_counterexample)
open PrimeWindowTowerCharactersSum (characterSum quotientBody quotient_body_at)
open PrimeWindowTowerClassSum (retained_column_readback class_euler_sum_capped)
open PrimeWindowTowerOrthogonality (progressionBody)
open StageOneOverlapLogDerivative (comparisonCost logDerivative logarithmic_derivative_against_progression
  progressionPrecision taylorStage workingPrecision)

variable {n : ℕ} {Γ : List (Fm PTm n)}

/-! ### The common schedule -/

/-- The precision of the Dirichlet names. -/
def nameClock (r b : PTm n) : PTm n :=
  RetainedEulerQuotientSchedule.observation b (progressionPrecision r b) (unit r)

/-- The cutoff of every Euler head. -/
def headCutoff (r b : PTm n) : PTm n :=
  RetainedEulerQuotientSchedule.cutoff b (nameClock r b) (unit r)

/-- The phase and logarithm clock of every Euler head. -/
def headPrecision (r b : PTm n) : PTm n :=
  RetainedEulerQuotientSchedule.precision b (nameClock r b) (headCutoff r b) (unit r)

/-- The root clock of the weights; it depends on the point, not on the ordinal. -/
def headClock (r a b u v den : PTm n) : PTm n :=
  cutoffClock (headCutoff r b) (headPrecision r b) (headPrecision r b) a b u v den

private theorem paid (r b s : PTm n) (h : Γ ⊢[PRAAx] le (progressionPrecision r b) s) :
    Γ ⊢[PRAAx] le (comparisonCost b*unit r) (unit s) := by
  let A := comparisonCost b
  have base : Γ ⊢[PRAAx] le (A*unit r) (unit (workingPrecision r b)) :=
    le_congr (mul_comm (unit r) A) (pw_add two r (binaryLength A)).eqSymm
      (mul_le_mul_left (unit r) (binary_length_correct A).andE₁)
  exact le_trans base (unit_monotone (le_trans (le_add_right _ _) h))

private theorem cap_le (b : PTm n) : Γ ⊢[PRAAx] le (costCap b b) (comparisonCost b) :=
  le_trans (le_add_left _ _) (le_trans (le_add_right _ _) (le_add_right _ _))

private theorem divisor_le (b : PTm n) :
    Γ ⊢[PRAAx] le (two*denominatorLinear b) (comparisonCost b) :=
  le_trans (le_congr (one_mul _) (.eqRefl _) (mul_le_mul_right _ (Common.one_le_succ (num 5))))
    (le_add_left _ _)

/-- `−P'/P` in the form of `PrimeWindowTowerCharactersSum` is the negative of `P'/P`. -/
theorem log_derivative_read (q o J k a b H j : PTm n) :
    Γ ⊢[PRAAx] PrimeWindowTowerCharactersSum.logDerivative q o J k (centeredVertex J b H a j) ≐
      qnegative (logDerivative q o J k a b H j) :=
  (negative_product _ _).eqSymm

/-! ### One character -/

/-- **One character.** The finite Euler head of a nonprincipal ordinal on the common schedule is
within `3/2^r` of the negative logarithmic derivative of its retained Taylor table. -/
theorem euler_head_against_log_derivative (r q o J k a b H j : PTm n)
    (hq : Γ ⊢[PRAAx] le one q) (ho : Γ ⊢[PRAAx] lt o (count q)) (hb : Γ ⊢[PRAAx] le one b)
    (ha : Γ ⊢[PRAAx] lt b a) (h3 : Γ ⊢[PRAAx] le a (num 3*b))
    (hj : Γ ⊢[PRAAx] le j (two*(b*H))) (hH : Γ ⊢[PRAAx] le H (J+num 8))
    (hk : Γ ⊢[PRAAx] le (taylorStage r q J b) k) :
    Γ ⊢[PRAAx] distanceBounded
      (eulerHead q o (characterClock (headPrecision r b)) (headPrecision r b) (headClock r a b j (b*H) b)
        (headPrecision r b) a b j (b*H) b (headCutoff r b))
      (PrimeWindowTowerCharactersSum.logDerivative q o J k (centeredVertex J b H a j)) (num 3) (unit r) := by
  let s := nameClock r b
  let p := headPrecision r b
  let X := headCutoff r b
  let K := headClock r a b j (b*H) b
  let U := ap2 nameF s (data q o a b j (b*H) b one)
  let V := ap2 nameF s (data q o a b j (b*H) b zero)
  let y := quotientData q o a b j (b*H) b
  have hs : Γ ⊢[PRAAx] source q o a b b := .andI hq (.andI ho (.andI hb (.andI ha hb)))
  have hU := unit_positive (Γ := Γ) r
  have hS := unit_positive (Γ := Γ) s
  have late : Γ ⊢[PRAAx] le (progressionPrecision r b) s :=
    RetainedEulerQuotientSchedule.observation_later _ _ _
  have gap : Γ ⊢[PRAAx] RawCharacterDyadicRate.gap b a b :=
    .andI (le_of_lt ha) (le_congr (mul_comm b (succ b)) (.eqRefl _) (mul_le_mul_left b ha))
  have big : Γ ⊢[PRAAx] le (comparisonCost b) (unit s) :=
    le_trans (le_congr (Common.mul_one_right _) (.eqRefl _) (mul_le_mul_left _ (unit_positive r)))
      (paid r b s late)
  have approx : Γ ⊢[PRAAx] distanceBounded (eulerHead q o (characterClock p) p K p a b j (b*H) b X)
      (quotient U V) one (unit r) :=
    RetainedEulerQuotientSchedule.approximation q o a b j (b*H) b (progressionPrecision r b) (unit r) hs hU
  have sampled := sampled_quotient s q o a b j (b*H) b hs (le_trans (divisor_le b) big)
  have costPay : Γ ⊢[PRAAx] le (cost q o a b j (b*H) b*unit r) (one*unit s) :=
    le_congr (.eqRefl _) (one_mul _).eqSymm
      (le_trans (mul_le_mul_right (unit r) (le_trans (cost_le_cap q o a b b j (b*H) b hs hb gap) (cap_le b)))
        (paid r b s late))
  have named := distance_radius_mono _ _ _ _ one (unit r) hS hU costPay sampled
  have taylor := logarithmic_derivative_against_progression r q o J k s a b H j hq ho hb ha h3 hj hH hk late
  have toTaylor := distance_congr (.eqRefl _) (log_derivative_read q o J k a b H j).eqSymm (.eqRefl _) (.eqRefl _)
    (distance_symmetric _ _ _ _ hU taylor)
  exact distance_congr (.eqRefl _) (.eqRefl _) (by ipra_ring) (.eqRefl _)
    (distance_triangle_same _ _ _ _ _ _ hU approx (distance_triangle_same _ _ _ _ _ _ hU named toTaylor))

/-! ### All characters -/

/-- **All nonprincipal characters.** The column sums of the Euler-head matrix on the common
schedule are within `3·count q/2^r` of the sum of the Taylor logarithmic derivatives. -/
theorem heads_against_log_derivatives (r q J k a b H j : PTm n)
    (hq : Γ ⊢[PRAAx] le one q) (hb : Γ ⊢[PRAAx] le one b)
    (ha : Γ ⊢[PRAAx] lt b a) (h3 : Γ ⊢[PRAAx] le a (num 3*b))
    (hj : Γ ⊢[PRAAx] le j (two*(b*H))) (hH : Γ ⊢[PRAAx] le H (J+num 8))
    (hk : Γ ⊢[PRAAx] le (taylorStage r q J b) k) :
    let p := headPrecision r b
    let K := headClock r a b j (b*H) b
    let X := headCutoff r b
    let z := centeredVertex J b H a j
    Γ ⊢[PRAAx] distanceBounded
      (columnFirst (matrix weightBody) X (count q) (parameters q (characterClock p) (weightData p K p a b j (b*H) b)))
      (characterSum q J k z) (count q*num 3) (unit r) := by
  intro p K X z
  let P := parameters q (characterClock p) (weightData p K p a b j (b*H) b)
  let f := columnSumBody (matrix weightBody)
  let y := PrimeWindowTowerCharactersSum.quotientData q J k z
  let w := counterexample f quotientBody (count q) (pairT X P) y (num 3) (unit r)
  refine sum_distance_of_counterexample f quotientBody (count q) (pairT X P) y (num 3) (unit r)
    (unit_positive r) ?_
  let Δ := lt w (count q)::Γ
  have hw : Δ ⊢[PRAAx] lt w (count q) := Prf.hyp0
  have head := euler_head_against_log_derivative r q w J k a b H j hq.wk hw hb.wk ha.wk h3.wk hj.wk hH.wk hk.wk
  have left : Δ ⊢[PRAAx] inst2 f w (pairT X P) ≐ eulerHead q w (characterClock p) p K p a b j (b*H) b X :=
    (column_sum_at (matrix weightBody) w X P).eqTrans
      (retained_column_readback q (characterClock p) p K p a b j (b*H) b X w hw)
  exact distance_congr left.eqSymm (quotient_body_at w q J k z).eqSymm (.eqRefl _) (.eqRefl _) head

/-! ### The class sum -/

/-- **The class sum right of one.** The scaled von Mangoldt sum over the class one modulo `q` up
to the common cutoff is within the stated error of the sum of the Taylor logarithmic derivatives
of the nonprincipal characters plus the principal Euler prefix. -/
theorem class_sum_right (r q J k a b H j s' : PTm n)
    (hq : Γ ⊢[PRAAx] le one q) (hb : Γ ⊢[PRAAx] le one b)
    (ha : Γ ⊢[PRAAx] lt b a) (h3 : Γ ⊢[PRAAx] le a (num 3*b))
    (hj : Γ ⊢[PRAAx] le j (two*(b*H))) (hH : Γ ⊢[PRAAx] le H (J+num 8))
    (hk : Γ ⊢[PRAAx] le (taylorStage r q J b) k)
    (hcol : Γ ⊢[PRAAx] le (columnPrecision q s') (headPrecision r b)) :
    let p := headPrecision r b
    let K := headClock r a b j (b*H) b
    let X := headCutoff r b
    let z := centeredVertex J b H a j
    Γ ⊢[PRAAx] distanceBounded
      (qadd (characterSum q J k z) (eulerPrefix q p K p a b j (b*H) b X zero))
      (sum (progressionBody weightBody) X (parameters q (characterClock p) (weightData p K p a b j (b*H) b)))
      ((count q*num 3)*unit s'+(X*(binaryLength X*num 3))*unit r) (unit r*unit s') := by
  intro p K X z
  let P := parameters q (characterClock p) (weightData p K p a b j (b*H) b)
  let R := count q*num 3
  let D := unit r
  let S := unit s'
  let heads := columnFirst (matrix weightBody) X (count q) P
  let principal := eulerPrefix q p K p a b j (b*H) b X zero
  have hD : Γ ⊢[PRAAx] le one D := unit_positive r
  have hS : Γ ⊢[PRAAx] le one S := unit_positive s'
  have hcs : Γ ⊢[PRAAx] le (phasePrecisionFloor (columnPrecision q s')) (characterClock p) :=
    le_trans (add_le_add_right _ hcol) (le_add_left _ _)
  have nonprincipal : Γ ⊢[PRAAx] distanceBounded heads (characterSum q J k z) R D :=
    heads_against_log_derivatives r q J k a b H j hq hb ha h3 hj hH hk
  have first : Γ ⊢[PRAAx] distanceBounded (qadd (characterSum q J k z) principal)
      (qadd heads principal) (R*S) (D*S) :=
    distance_radius_scale hD hS
      (distance_congr (.eqRefl _) (.eqRefl _) (add_zero R) (.eqRefl _)
        (GaussianNameArithmetic.sum_distance _ _ _ _ R zero D hD
          (distance_symmetric _ _ _ _ hD nonprincipal) (distance_refl_zero principal D hD)))
  have second : Γ ⊢[PRAAx] distanceBounded (qadd heads principal)
      (sum (progressionBody weightBody) X P) ((X*(binaryLength X*num 3))*D) (D*S) :=
    distance_congr (.eqRefl _) (.eqRefl _)
      (show Γ ⊢[PRAAx] (X*((binaryLength X*num 3)*one))*D ≐ (X*(binaryLength X*num 3))*D by ipra_ring)
      (mul_comm S D)
      (distance_radius_scale hS hD
        (class_euler_sum_capped q (characterClock p) p K p a b j (b*H) b X s' (binaryLength X) hq hb
          (binary_length_correct X).andE₁ hcs))
  exact distance_triangle_same _ _ _ _ _ _ (positive_product D S hD hS) first second

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.StageOneOverlapClassSum
