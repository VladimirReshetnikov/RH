import IPRADerivations.AnalyticNumberTheory.GRH.Completion.PrimeWindowTowerGuardStage
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.PrimeWindowTowerCharactersPointwise
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.PrimeWindowTowerClassSum
import IPRADerivations.Analysis.Polynomials.Translation.GaussianInverseBinomialRows

/-!
# The class sum near one through the logarithmic derivatives of the characters

The level is `q = M^e` with `2 ≤ M`, `4 ∣ M`, `2 ≤ e`. The point is a vertex
`z = centeredVertex J b H a j` of the dyadic mesh `b = 2^β`, the centered coordinate of
`s = a/b + i·(j/b - H)`, in the disk of radius `1/N` about `1`, where `M^e ≤ N^A` and
`PrimeWindowTowerGuard.guardThreshold M A ≤ N`.

* `logDerivative q o J k z` is `-V'/V` for the scheduled Taylor table of the nonprincipal ordinal
  `o` at the stage `k`; `characterSum q J k z` is its sum over the ordinals `o < count q`.
* `character_sum_bounded`: `|characterSum q J k z| ≤ count q · N`, for a stage
  `k ≥ uniformStage M e J S`. This uses the near-one guard only.
* `heads_against_log_derivatives`: the sum over `o < count q` of the finite Euler heads
  `Σ_{t ≤ X} Λ(t)·χ_o(t)·t^(-s)` is within `count q` times the error of
  `PrimeWindowTowerGuard.euler_head_near_one` of `characterSum q J k z`.
* `class_sum_near_one`: the sum of `Λ(t)·t^(-s)·progressionValue q t` over `1 ≤ t ≤ X`, which is
  `count q + 1` times the sum over `t ≡ 1 (mod q)`, is within

      count q · (2·N·errorNumerator X l p E / errorDenominator l p E
          + (14·N + 8·derivativeCap q J·N²) / 2^σ) + 3·B·X / 2^s

  of `characterSum q J k z + eulerPrefix q l K p a b j (b·H) b X 0`, the sum of the logarithmic
  derivatives of the nonprincipal characters plus the principal Euler prefix. Here `X ≤ 2^B`.

All hypotheses are inequalities between terms and the two geometric conditions `gap` (the real
part is at least `1 + 1/g`) and `withinAxis` (the disk). The clock `K` of the weights is the cutoff
clock of the Euler-head comparison; it does not depend on the ordinal.
-/

set_option autoImplicit false
set_option maxHeartbeats 1600000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.PrimeWindowTowerCharactersSum

open_ipra
open LeanProofs.IPRA.Analysis
open CharacterRootPhaseCutoffs (phasePrecisionFloor)
open GeneratedExponentTables (count)
open GaussianCoefficientNameBounds (unit unit_positive)
open GaussianInverseBinomialRows (negative_product)
open GaussianRationalDistanceOrder (distance_congr distance_radius_scale distance_symmetric
  distance_triangle_same)
open GaussianRationalFiniteSum (sum)
open GaussianRationalFubini (columnSumBody columnFirst column_sum_at zero_body_sum)
open GaussianRationalHorner (positive_product qadd qmul qzero)
open GaussianRationalMetric (bounded distanceBounded qnegative)
open GaussianRationalPowerDifference (distance_refl_zero)
open GaussianRationalQuotientPerturbation (quotient)
open GaussianRationalReciprocal (bound_congr bounded_negative reciprocal)
open GaussianReconstructionRoots (distance_zero_iff)
open QuadraticRightBoxGrid (centeredVertex)
open QuarticTaylorBudgets (coefficientPrecisionFor)
open RawCharacterDyadicRate (gap)
open RawCharacterFractionalLogName (tailIndex characterClock)
open RawCharacterFractionalLogTail (stage)
open RetainedAxisGridDistance (withinAxis)
open RetainedCharacterColumnCancellation (columnPrecision)
open RetainedTaylorDegreeBudget (outerNumerator magnitude)
open RetainedTaylorEvaluationName (scheduled)
open RetainedTaylorHornerRefinement (tableAt)
open RetainedTaylorUniformDerivativeBound (derivativeCap)
open RetainedVaryingEulerCutoffClock (cutoffClock)
open RetainedVaryingEulerProduct (errorDenominator errorNumerator eulerHead threshold)
open PrincipalRightVaryingMomentRetiming (eulerPrefix)
open PrimeRemainderEulerCharacterFubini (parameters matrix)
open PrimeRemainderComplexFiniteEuler (weightData weightBody)
open PrimeWindowTowerCharactersPointwise (counterexample sum_distance_of_counterexample)
open PrimeWindowTowerClassSum (retained_column_readback class_euler_sum_capped)
open PrimeWindowTowerGuard (guardThreshold scheduled_guard euler_head_near_one)
open PrimeWindowTowerGuardStage (uniformStage guard_stage_le_uniform)
open PrimeWindowTowerIncrementEulerHead (clockFloor)
open PrimeWindowTowerIncrementMesh (meshPrecision)
open PrimeWindowTowerIncrementMeshThreshold (meshThreshold)
open PrimeWindowTowerOrthogonality (progressionBody)

variable {n : ℕ} {Γ : List (Fm PTm n)}

/-- The negative logarithmic derivative `-V'/V` of the scheduled Taylor table of the ordinal `o`
of the level `q`, in the chart `J`, at the stage `k` and the centered point `z`. -/
def logDerivative (q o J k z : PTm n) : PTm n :=
  quotient
    (qnegative (GaussianRationalHornerDerivative.evaluate
      (tableAt q o J k (coefficientPrecisionFor q J k)) z))
    (scheduled q o J k z)

ipra_subst logDerivative [GaussianRationalQuotientPerturbation.subst_quotient,
  GaussianRationalMetric.subst_qnegative,GaussianRationalHornerDerivative.subst_evaluate,
  RetainedTaylorHornerRefinement.subst_tableAt,QuarticTaylorBudgets.subst_coefficientPrecisionFor,
  RetainedTaylorEvaluationName.subst_scheduled]

/-- The packed parameters of the sum over the ordinals. -/
def quotientData (q J k z : PTm n) : PTm n := pairT q (pairT J (pairT k z))

/-- The logarithmic derivative at the ordinal `var 0` with the parameters packed in `var 1`. -/
def quotientBody : PTm 2 :=
  logDerivative (fstT (var 1)) (var 0) (fstT (sndT (var 1))) (fstT (sndT (sndT (var 1))))
    (sndT (sndT (sndT (var 1))))

theorem quotient_body_at (o q J k z : PTm n) :
    Γ ⊢[PRAAx] inst2 quotientBody o (quotientData q J k z) ≐ logDerivative q o J k z := by
  let y := quotientData q J k z
  have read : inst2 quotientBody o y =
      logDerivative (fstT y) o (fstT (sndT y)) (fstT (sndT (sndT y)))
        (sndT (sndT (sndT y))) := by
    change Syn.subst ![o,y] quotientBody = _
    simp only [quotientBody,subst_logDerivative,subst_fstT,subst_sndT,Syn.subst_var,
      Matrix.cons_val_zero,Matrix.cons_val_one]
  rw [read]
  have e₁ : Γ ⊢[PRAAx] fstT y ≐ q := fst_pair _ _
  have r₁ : Γ ⊢[PRAAx] sndT y ≐ pairT J (pairT k z) := snd_pair _ _
  have e₂ : Γ ⊢[PRAAx] fstT (sndT y) ≐ J := (congrFst r₁).eqTrans (fst_pair _ _)
  have r₂ : Γ ⊢[PRAAx] sndT (sndT y) ≐ pairT k z := (congrSnd r₁).eqTrans (snd_pair _ _)
  have e₃ : Γ ⊢[PRAAx] fstT (sndT (sndT y)) ≐ k := (congrFst r₂).eqTrans (fst_pair _ _)
  have e₄ : Γ ⊢[PRAAx] sndT (sndT (sndT y)) ≐ z := (congrSnd r₂).eqTrans (snd_pair _ _)
  ipra_congr (logDerivative (var 0) (var 1) (var 2) (var 3) (var 4) : PTm 5)
    with [e₁,.eqRefl o,e₂,e₃,e₄] using [subst_logDerivative]

/-- The sum over the nonprincipal ordinals `o < count q` of the negative logarithmic derivatives
of the scheduled Taylor tables. -/
def characterSum (q J k z : PTm n) : PTm n :=
  sum quotientBody (count q) (quotientData q J k z)

/-- **The bound for the nonprincipal part.** At a mesh vertex in the disk of radius `1/N` about
`1`, the sum of the logarithmic derivatives of the nonprincipal characters of the level `M^e` has
absolute value at most `count (M^e) · N`. -/
theorem character_sum_bounded (M A e J k S H i r N : PTm n)
    (hM : Γ ⊢[PRAAx] le two M) (h4 : Γ ⊢[PRAAx] dvd (two*two) M) (he : Γ ⊢[PRAAx] le two e)
    (hS : Γ ⊢[PRAAx] le one S) (hH : Γ ⊢[PRAAx] le H (num 8))
    (hi₁ : Γ ⊢[PRAAx] le S (num 32*i)) (hi₂ : Γ ⊢[PRAAx] le i (num 4*S))
    (hr : Γ ⊢[PRAAx] lt r (two*(S*H)))
    (level : Γ ⊢[PRAAx] le (pw M e) (pw N A))
    (hN : Γ ⊢[PRAAx] le (guardThreshold M A) N)
    (near : Γ ⊢[PRAAx] withinAxis S H i r N)
    (hk : Γ ⊢[PRAAx] le (uniformStage M e J S) k) :
    Γ ⊢[PRAAx] bounded (characterSum (pw M e) J k (centeredVertex J S H i r))
      (count (pw M e)*N) one := by
  let q := pw M e
  let z := centeredVertex J S H i r
  let y := quotientData q J k z
  let w := counterexample quotientBody (qzero : PTm 2) (count q) y y N one
  have terms : Γ ⊢[PRAAx] distanceBounded (sum quotientBody (count q) y)
      (sum (qzero : PTm 2) (count q) y) (count q*N) one := by
    refine sum_distance_of_counterexample quotientBody (qzero : PTm 2) (count q) y y N one
      (le_refl one) ?_
    let Δ := lt w (count q)::Γ
    have hw : Δ ⊢[PRAAx] lt w (count q) := Prf.hyp0
    have g := (scheduled_guard M A e w J k S H i r N hM.wk h4.wk he.wk hw hS.wk hH.wk hi₁.wk
      hi₂.wk hr.wk level.wk hN.wk near.wk
      (le_trans (guard_stage_le_uniform M e w J S hw) hk.wk)).andE₂
    have value : Δ ⊢[PRAAx] bounded (logDerivative q w J k z) N one :=
      bound_congr (negative_product _ _) (.eqRefl _) (.eqRefl _)
        (bounded_negative _ _ _ (le_refl one) g)
    have z0 : inst2 (qzero : PTm 2) w y = qzero := by simp [inst2]
    rw [z0]
    exact distance_congr (quotient_body_at w q J k z).eqSymm (.eqRefl _) (.eqRefl _) (.eqRefl _)
      ((distance_zero_iff _ _ _ (le_refl one)).iffMpr value)
  exact (distance_zero_iff _ _ _ (le_refl one)).iffMp
    (distance_congr (.eqRefl _) (zero_body_sum (count q) y) (.eqRefl _) (.eqRefl _) terms)

/-- **The nonprincipal Euler heads against the logarithmic derivatives.** At a vertex of the
dyadic mesh in the disk of radius `1/N` about `1` with gap `g`, the sum over the ordinals
`o < count (M^e)` of the finite Euler heads is within `count (M^e)` times the error of
`PrimeWindowTowerGuard.euler_head_near_one` of the sum of the logarithmic derivatives. -/
theorem heads_against_log_derivatives (σ β X E M A e J k a g H j c l floor p N : PTm n)
    (hM : Γ ⊢[PRAAx] le two M) (h4 : Γ ⊢[PRAAx] dvd (two*two) M) (he : Γ ⊢[PRAAx] le two e)
    (ha : Γ ⊢[PRAAx] lt (unit β) a) (hr : Γ ⊢[PRAAx] le a (num 4*unit β))
    (hj : Γ ⊢[PRAAx] lt j (two*(unit β*H))) (hH : Γ ⊢[PRAAx] le H (num 8))
    (hE : Γ ⊢[PRAAx] le one E)
    (hg : Γ ⊢[PRAAx] le one g) (hgb : Γ ⊢[PRAAx] le g (unit β))
    (hgap : Γ ⊢[PRAAx] gap g a (unit β))
    (hXE : Γ ⊢[PRAAx] le (threshold (unit β) E) X)
    (hX0 : Γ ⊢[PRAAx] le (stage (tailIndex σ zero (unit β)) zero (unit β)) X)
    (hX1 : Γ ⊢[PRAAx] le (stage (tailIndex σ one g) one g) X)
    (hc : Γ ⊢[PRAAx] le (characterClock p) c)
    (hfloor : Γ ⊢[PRAAx] le (clockFloor σ (meshPrecision σ β) (unit β)) floor)
    (hp : Γ ⊢[PRAAx] le (clockFloor σ (meshPrecision σ β) (unit β)) p)
    (hpβ : Γ ⊢[PRAAx] le (β+β) p)
    (hl : Γ ⊢[PRAAx] le (clockFloor σ (meshPrecision σ β) (unit β)) l)
    (hk : Γ ⊢[PRAAx] le (RetainedTaylorEvaluationName.clock (meshPrecision σ β)) k)
    (hkGuard : Γ ⊢[PRAAx] le (uniformStage M e J (unit β)) k)
    (large : Γ ⊢[PRAAx] le (meshThreshold σ g) β)
    (taylor : Γ ⊢[PRAAx] le
      (magnitude (pw M e) J*outerNumerator J*outerNumerator J*outerNumerator J*unit σ) (unit β))
    (level : Γ ⊢[PRAAx] le (pw M e) (pw N A))
    (hN : Γ ⊢[PRAAx] le (guardThreshold M A) N)
    (near : Γ ⊢[PRAAx] withinAxis (unit β) H a j N)
    (hs : Γ ⊢[PRAAx] le (num 8*N) (unit σ)) :
    let q := pw M e
    let b := unit β
    let K := cutoffClock X floor p a b j (b*H) b
    let z := centeredVertex J b H a j
    Γ ⊢[PRAAx] distanceBounded
      (columnFirst (matrix weightBody) X (count q)
        (parameters q c (weightData l K p a b j (b*H) b)))
      (characterSum q J k z)
      (count q*(((two*N)*errorNumerator X l p E)*unit σ+
        (num 7*(two*N)+derivativeCap q J*((two*N)*N*num 4))*errorDenominator l p E))
      (errorDenominator l p E*unit σ) := by
  intro q b K z
  let P := parameters q c (weightData l K p a b j (b*H) b)
  let f := columnSumBody (matrix weightBody)
  let y := quotientData q J k z
  let R := ((two*N)*errorNumerator X l p E)*unit σ+
    (num 7*(two*N)+derivativeCap q J*((two*N)*N*num 4))*errorDenominator l p E
  let D := errorDenominator l p E*unit σ
  let w := counterexample f quotientBody (count q) (pairT X P) y R D
  have hD : Γ ⊢[PRAAx] le one D :=
    positive_product _ _
      (positive_product E (unit p*unit l) hE
        (positive_product _ _ (unit_positive p) (unit_positive l)))
      (unit_positive σ)
  refine sum_distance_of_counterexample f quotientBody (count q) (pairT X P) y R D hD ?_
  let Δ := lt w (count q)::Γ
  have hw : Δ ⊢[PRAAx] lt w (count q) := Prf.hyp0
  have head := euler_head_near_one σ β X E M A e w J k a g H j c l floor p N hM.wk h4.wk he.wk hw
    ha.wk hr.wk hj.wk hH.wk hE.wk hg.wk hgb.wk hgap.wk hXE.wk hX0.wk hX1.wk hc.wk hfloor.wk hp.wk
    hpβ.wk hl.wk hk.wk (le_trans (guard_stage_le_uniform M e w J (unit β) hw) hkGuard.wk)
    large.wk taylor.wk level.wk hN.wk near.wk hs.wk
  have left : Δ ⊢[PRAAx] inst2 f w (pairT X P) ≐ eulerHead q w c l K p a b j (b*H) b X :=
    (column_sum_at (matrix weightBody) w X P).eqTrans
      (retained_column_readback q c l K p a b j (b*H) b X w hw)
  exact distance_congr left.eqSymm (quotient_body_at w q J k z).eqSymm (.eqRefl _) (.eqRefl _)
    head

/-- **The class sum near one.** At a vertex of the dyadic mesh in the disk of radius `1/N` about
`1` with gap `g`, the von Mangoldt sum over the class one modulo `M^e`, scaled by the number of
characters, is within the stated error of the sum of the logarithmic derivatives of the
nonprincipal characters plus the principal Euler prefix. -/
theorem class_sum_near_one (σ β X E M A e J k a g H j c l floor p N s B : PTm n)
    (hM : Γ ⊢[PRAAx] le two M) (h4 : Γ ⊢[PRAAx] dvd (two*two) M) (he : Γ ⊢[PRAAx] le two e)
    (ha : Γ ⊢[PRAAx] lt (unit β) a) (hr : Γ ⊢[PRAAx] le a (num 4*unit β))
    (hj : Γ ⊢[PRAAx] lt j (two*(unit β*H))) (hH : Γ ⊢[PRAAx] le H (num 8))
    (hE : Γ ⊢[PRAAx] le one E)
    (hg : Γ ⊢[PRAAx] le one g) (hgb : Γ ⊢[PRAAx] le g (unit β))
    (hgap : Γ ⊢[PRAAx] gap g a (unit β))
    (hXE : Γ ⊢[PRAAx] le (threshold (unit β) E) X)
    (hX0 : Γ ⊢[PRAAx] le (stage (tailIndex σ zero (unit β)) zero (unit β)) X)
    (hX1 : Γ ⊢[PRAAx] le (stage (tailIndex σ one g) one g) X)
    (hXB : Γ ⊢[PRAAx] le X (unit B))
    (hc : Γ ⊢[PRAAx] le (characterClock p) c)
    (hcs : Γ ⊢[PRAAx] le (phasePrecisionFloor (columnPrecision (pw M e) s)) c)
    (hfloor : Γ ⊢[PRAAx] le (clockFloor σ (meshPrecision σ β) (unit β)) floor)
    (hp : Γ ⊢[PRAAx] le (clockFloor σ (meshPrecision σ β) (unit β)) p)
    (hpβ : Γ ⊢[PRAAx] le (β+β) p)
    (hl : Γ ⊢[PRAAx] le (clockFloor σ (meshPrecision σ β) (unit β)) l)
    (hk : Γ ⊢[PRAAx] le (RetainedTaylorEvaluationName.clock (meshPrecision σ β)) k)
    (hkGuard : Γ ⊢[PRAAx] le (uniformStage M e J (unit β)) k)
    (large : Γ ⊢[PRAAx] le (meshThreshold σ g) β)
    (taylor : Γ ⊢[PRAAx] le
      (magnitude (pw M e) J*outerNumerator J*outerNumerator J*outerNumerator J*unit σ) (unit β))
    (level : Γ ⊢[PRAAx] le (pw M e) (pw N A))
    (hN : Γ ⊢[PRAAx] le (guardThreshold M A) N)
    (near : Γ ⊢[PRAAx] withinAxis (unit β) H a j N)
    (hs : Γ ⊢[PRAAx] le (num 8*N) (unit σ)) :
    let q := pw M e
    let b := unit β
    let K := cutoffClock X floor p a b j (b*H) b
    let z := centeredVertex J b H a j
    Γ ⊢[PRAAx] distanceBounded
      (qadd (characterSum q J k z) (eulerPrefix q l K p a b j (b*H) b X zero))
      (sum (progressionBody weightBody) X (parameters q c (weightData l K p a b j (b*H) b)))
      ((count q*(((two*N)*errorNumerator X l p E)*unit σ+
          (num 7*(two*N)+derivativeCap q J*((two*N)*N*num 4))*errorDenominator l p E))*unit s+
        (X*(B*num 3))*(errorDenominator l p E*unit σ))
      ((errorDenominator l p E*unit σ)*unit s) := by
  intro q b K z
  let P := parameters q c (weightData l K p a b j (b*H) b)
  let R := count q*(((two*N)*errorNumerator X l p E)*unit σ+
    (num 7*(two*N)+derivativeCap q J*((two*N)*N*num 4))*errorDenominator l p E)
  let D := errorDenominator l p E*unit σ
  let S := unit s
  let heads := columnFirst (matrix weightBody) X (count q) P
  let principal := eulerPrefix q l K p a b j (b*H) b X zero
  have hD : Γ ⊢[PRAAx] le one D :=
    positive_product _ _
      (positive_product E (unit p*unit l) hE
        (positive_product _ _ (unit_positive p) (unit_positive l)))
      (unit_positive σ)
  have hS : Γ ⊢[PRAAx] le one S := unit_positive s
  have hq : Γ ⊢[PRAAx] le one q := pw_one_le (le_of_lt hM) e
  have nonprincipal : Γ ⊢[PRAAx] distanceBounded heads (characterSum q J k z) R D :=
    heads_against_log_derivatives σ β X E M A e J k a g H j c l floor p N hM h4 he ha hr hj hH hE
      hg hgb hgap hXE hX0 hX1 hc hfloor hp hpβ hl hk hkGuard large taylor level hN near hs
  have first : Γ ⊢[PRAAx] distanceBounded (qadd (characterSum q J k z) principal)
      (qadd heads principal) (R*S) (D*S) :=
    distance_radius_scale hD hS
      (distance_congr (.eqRefl _) (.eqRefl _) (add_zero R) (.eqRefl _)
        (GaussianNameArithmetic.sum_distance _ _ _ _ R zero D hD
          (distance_symmetric _ _ _ _ hD nonprincipal) (distance_refl_zero principal D hD)))
  have second : Γ ⊢[PRAAx] distanceBounded (qadd heads principal)
      (sum (progressionBody weightBody) X P) ((X*(B*num 3))*D) (D*S) :=
    distance_congr (.eqRefl _) (.eqRefl _)
      (show Γ ⊢[PRAAx] (X*((B*num 3)*one))*D ≐ (X*(B*num 3))*D by ipra_ring) (mul_comm S D)
      (distance_radius_scale hS hD
        (class_euler_sum_capped q c l K p a b j (b*H) b X s B hq (unit_positive β) hXB hcs))
  exact distance_triangle_same _ _ _ _ _ _ (positive_product D S hD hS) first second

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.PrimeWindowTowerCharactersSum
