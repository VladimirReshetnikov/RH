import IPRADerivations.AnalyticNumberTheory.GRH.Primes.Windows.PrimeRemainderRetainedDerivativeAlignment
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.StageOneOverlapChart

/-!
# The retained Taylor derivative against the first logarithmic moment, off the real axis

`PrimeRemainderRetainedDerivativeAlignment.derivative_against_log_name` compares the Horner
derivative of the retained Taylor polynomial with `−Σ χ(m) log m · m^{-s}` (the negative first
logarithmic moment of the original fractional Dirichlet name) at a real point `s = a/b`,
`b < a ≤ 3b`. This module proves the same comparison at the complex point

  `s = a/b + i·(j − b·H)/b`,   `1 < a/b ≤ 3`,   `j ≤ 2·b·H`,   `H ≤ J + 8`,

with the SAME stage `derivativeStage r q J b` and the same error `1/2^r`, both independent of the
ordinate (`derivative_against_log_name`). The proof is the real one with every Dirichlet row taken
at the complex ordinate: all row, tail and step bounds used there are uniform in the ordinate
(`|m^{-it}| = 1`), and the only new inputs are the complex chart of `StageOneOverlapChart` and the
recoding of the ordinate under the refinement `b ↦ b·D` (`prefix_scaled`).

Nothing is assumed beyond the hypotheses in the signature.
-/

set_option autoImplicit false
set_option maxHeartbeats 1200000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.StageOneOverlapDerivative

open_ipra
open LeanProofs.IPRA.Analysis
open ChangedLevelPrimePrefix (source_row subst_prefixData)
open GaussianCoefficientNameBounds (unit unit_positive)
open GaussianDominantPairAlgebra (radius_bounded)
open GaussianNamedDifference (difference_distance negative_distance)
open GaussianRationalDistanceOrder (distance_congr distance_radius_mono distance_symmetric distance_triangle_same)
open GaussianRationalHorner (positive_product)
open GaussianRationalMetric (distanceBounded qnegative)
open GaussianRationalRoundedPower (distance_mul_left_one)
open GaussianRationalSyntheticDivision (qmul_congr)
open GeneratedExponentTables (count)
open PrimeRemainderRealPrefixStep (retained_prefix_step)
open PrimeRemainderRealWeightStep (weightFloor)
open PrimeRemainderRetainedDerivativeAlignment (derivativeStage)
open PrimeRemainderRetainedDerivativeClock
  (clocks_pays_prefix cutoff cutoffBits cutoff_bits_le_step cutoff_pays_log logPrecision mesh_pays_chart
   mesh_pays_prefix precisionFloor rate rowCost shell stepDen stepExponent valuePrecision value_tail_pays)
open PrimeRemainderRetainedRateTail (prefix_against_value_name)
open PrimeRemainderRetainedRealChart (forward_chart_guard forward_right_guard)
open StageOneOverlapChart (derivative forward_difference_against_derivative ordinate_scaled value_against_name vertex)
open RawCharacterDyadicRate (gap)
open RawCharacterFractionalLogName (characterClock data nameF observationClock sample_at source tailIndex)
open RawCharacterFractionalLogTail (stage)
open RawCharacterPrunedSampling (shortPrefix)
open RetainedTaylorEvaluationName (clock scheduled)

variable {n : ℕ} {Γ : List (Fm PTm n)}

/-- Refining the representation of the point by a factor `D` recodes the ordinate data, with the
negative ordinate part given in any equal form. -/
theorem prefix_scaled (X q o c K p a b u v den D v' : PTm n)
    (hq : Γ ⊢[PRAAx] le one q) (hden : Γ ⊢[PRAAx] le one den) (hD : Γ ⊢[PRAAx] le one D)
    (hv : Γ ⊢[PRAAx] v*D ≐ v') :
    Γ ⊢[PRAAx] shortPrefix X q o c K p a b u v den ≐
      shortPrefix X q o c K p a b (u*D) v' (den*D) := by
  change Γ ⊢[PRAAx] GaussianRationalFiniteSum.sum CorrectedCharacterWeightedTail.body X
      (ChangedLevelPrimePrefix.prefixData q o c K p a b u v den) ≐
    GaussianRationalFiniteSum.sum CorrectedCharacterWeightedTail.body X
      (ChangedLevelPrimePrefix.prefixData q o c K p a b (u*D) v' (den*D))
  apply GaussianRationalFiniteSum.sum_congr_bounded; unfold GaussianRationalFiniteSum.termsEqual
  ipra_enter [hi] with [hq, hden, hD, hv] using [subst_prefixData, PTm.subst_mul]
  refine (source_row _ _ _ _ _ _ _ _ _ _ (var 0) (Common.pos_of_one_le hq)).eqTrans
    ((qmul_congr (.eqRefl _) ?_).eqTrans (source_row _ _ _ _ _ _ _ _ _ _ (var 0) (Common.pos_of_one_le hq)).eqSymm)
  exact (RetainedEulerOrdinateRecoding.weighted_phase_scaled _ _ _ _ _ _ _ _ (succ (var 0)) hden hD).eqTrans
    (by ipra_congr (ComplexQuarticVariation.weightedPhase (var 0) (var 1) (var 2) (var 3)
      (var 4) (var 5) (var 6) (var 7) : PTm 8)
      with [.eqRefl _, .eqRefl _, .eqRefl _, .eqRefl _, .eqRefl _, hv, .eqRefl _, .eqRefl _])

private theorem value_against_prefix (q o J k a b H j R X t s c K p M : PTm n)
    (hq : Γ ⊢[PRAAx] le one q) (ho : Γ ⊢[PRAAx] lt o (count q))
    (hb : Γ ⊢[PRAAx] le one b) (ha : Γ ⊢[PRAAx] lt b a) (h4 : Γ ⊢[PRAAx] le a (num 4*b))
    (hj : Γ ⊢[PRAAx] le j (two*(b*H))) (hH : Γ ⊢[PRAAx] le H (J+num 8))
    (hg : Γ ⊢[PRAAx] gap R a b) (hR : Γ ⊢[PRAAx] le one R)
    (hs : Γ ⊢[PRAAx] RetainedPrimePowerEulerLine.source q o c p b)
    (hk : Γ ⊢[PRAAx] le (clock s) k)
    (hX : Γ ⊢[PRAAx] X ≐ GaussianDyadicRowTail.cutoff R t)
    (hM : Γ ⊢[PRAAx] le X M) (hM' : Γ ⊢[PRAAx] le (stage (tailIndex s zero b) zero b) M)
    (hC : Γ ⊢[PRAAx] le (characterClock (observationClock s zero b)) c)
    (hK : Γ ⊢[PRAAx] le (observationClock s zero b) K) (hP : Γ ⊢[PRAAx] le (observationClock s zero b) p)
    (pay : Γ ⊢[PRAAx] le ((two*(two*unit R))*unit s) (unit t)) :
    Γ ⊢[PRAAx] distanceBounded (scheduled q o J k (vertex J a b H j))
      (shortPrefix X q o c K p a b j (b*H) b) (num 5) (unit s) := by
  let V := unit s
  have hV := unit_positive (Γ := Γ) s
  have read : Γ ⊢[PRAAx] shortPrefix (GaussianDyadicRowTail.cutoff R t) q o c K p a b j (b*H) b ≐
      shortPrefix X q o c K p a b j (b*H) b := by
    unfold shortPrefix CorrectedCharacterScheduledTail.rawFiniteValue
    exact GaussianRationalFiniteSum.sum_index_congr _ hX.eqSymm (.eqRefl _)
  have near : Γ ⊢[PRAAx] distanceBounded (shortPrefix X q o c K p a b j (b*H) b)
      (ap2 nameF s (data q o a b j (b*H) b zero)) two V := by
    refine distance_radius_mono _ _ _ _ two V (positive_product _ _ (unit_positive t) hV) hV ?_
      (distance_congr read (.eqRefl _) (.eqRefl _) (.eqRefl _)
        (prefix_against_value_name s t M q o c K p a b j (b*H) b R
          (.andI hq (.andI ho (.andI hb (.andI ha hb)))) hs hg hR (le_congr hX (.eqRefl _) hM) hM' hC hK hP))
    ipra_le! with [mul_le_mul_right V pay]
  exact distance_congr (.eqRefl _) (.eqRefl _) (by ipra_ring) (.eqRefl _)
    (distance_triangle_same _ _ _ _ _ _ hV (value_against_name s k q o J a b H j hq ho hb ha h4 hj hH hk)
      (distance_symmetric _ _ _ _ hV near))

private theorem cut_gap (a b : PTm n) (ha : Γ ⊢[PRAAx] lt b a) : Γ ⊢[PRAAx] gap (rate b) a b := by
  unfold gap rate; exact .andI (by ipra_le!) (by ipra_le! with [mul_le_mul_left (two*b) ha])

private theorem forward_gap (R a b D : PTm n) (h : Γ ⊢[PRAAx] gap R a b) :
    Γ ⊢[PRAAx] gap R (a*D+b) (b*D) :=
  .andI (by ipra_le! with [mul_le_mul_right D h.andE₁]) (by ipra_le! with [mul_le_mul_right D h.andE₂])

/-- Every sufficiently late retained Taylor polynomial has the negative first logarithmic
Dirichlet moment as its derivative at the complex point `a/b + i·(j − b·H)/b`; the stage and the
error do not depend on the ordinate. -/
theorem derivative_against_log_name (r q o J k a b H j : PTm n)
    (hq : Γ ⊢[PRAAx] le one q) (ho : Γ ⊢[PRAAx] lt o (count q)) (hb : Γ ⊢[PRAAx] le one b)
    (ha : Γ ⊢[PRAAx] lt b a) (h3 : Γ ⊢[PRAAx] le a (num 3*b))
    (hj : Γ ⊢[PRAAx] le j (two*(b*H))) (hH : Γ ⊢[PRAAx] le H (J+num 8))
    (hk : Γ ⊢[PRAAx] le (derivativeStage r q J b) k) :
    Γ ⊢[PRAAx] distanceBounded (derivative q o J k a b H j)
      (qnegative (ap2 nameF (logPrecision r) (data q o a b j (b*H) b one))) one (unit r) := by
  let D := stepDen r q J b
  let R := rate b
  let T := b*D
  let A := a*D+b
  let B := cutoffBits r q J b
  let X := cutoff r q J b
  let t := shell r q J b
  let s := valuePrecision r q J b
  let l := logPrecision r
  let U := unit l
  let v0 := observationClock s zero b
  let v1 := observationClock s zero T
  let vL := observationClock l one b
  let costs := v0+v1+vL
  let p := costs+(precisionFloor r q J b+num 7)
  let K := costs+weightFloor p b D
  let c := characterClock v0+characterClock v1+characterClock vL+num 552
  let M0 := X+stage (tailIndex s zero b) zero b
  let M1 := X+stage (tailIndex s zero T) zero T
  have hD : Γ ⊢[PRAAx] le one D := unit_positive _
  have hU : Γ ⊢[PRAAx] le one U := unit_positive l
  have hT : Γ ⊢[PRAAx] le one T := positive_product _ _ hb hD
  have hR : Γ ⊢[PRAAx] le one R := positive_product _ _ Common.one_le_two hb
  have hA := forward_right_guard a b D hb (le_of_lt ha)
  have hA4 := forward_chart_guard a b D h3 hD
  have smallP : Γ ⊢[PRAAx] le (num 7) p := le_trans (le_add_left _ _) (le_add_left _ _)
  have euler (d : PTm n) (h : Γ ⊢[PRAAx] le one d) : Γ ⊢[PRAAx] RetainedPrimePowerEulerLine.source q o c p d :=
    .andI hq (.andI ho (.andI (by ipra_le! using [c]) (.andI smallP h)))
  have bridge0 := value_against_prefix q o J k a b H j R X t s c K p M0 hq ho hb ha (by ipra_le!) hj hH
    (cut_gap a b ha) hR (euler b hb) hk (.eqRefl _) (le_add_right _ _) (le_add_left _ _)
    (by ipra_le! using [c]) (by ipra_le! using [K, costs]) (by ipra_le! using [p, costs])
    (value_tail_pays r q J b)
  have bridge1 := value_against_prefix q o J k A T H (j*D) R X t s c K p M1 hq ho hT hA hA4
    (ordinate_scaled b H j D hj) hH (forward_gap R a b D (cut_gap a b ha)) hR (euler T hT) hk
    (.eqRefl _) (le_add_right _ _) (le_add_left _ _)
    (by ipra_le! using [c]) (by ipra_le! using [K, costs]) (by ipra_le! using [p, costs])
    (value_tail_pays r q J b)
  have divided := distance_mul_left_one (unit_positive s) (radius_bounded D one (le_refl _))
    (difference_distance _ _ _ _ (num 5) (num 5) (unit s) (unit_positive s)
      (distance_congr (.eqRefl _) (prefix_scaled X q o c K p A T j (b*H) b D (T*H) hq hb hD
        (show Γ ⊢[PRAAx] (b*H)*D ≐ T*H by dsimp only [T]; ipra_ring)).eqSymm (.eqRefl _) (.eqRefl _) bridge1)
      bridge0)
  have sRead : Γ ⊢[PRAAx] unit s ≐ D*(U*num 4) :=
    (pw_add two (stepExponent r q J b) (r+num 6)).eqTrans (congrMul (.eqRefl _)
      ((congrAp2 powF (by unfold l logPrecision; ipra_ring : Γ ⊢[PRAAx] r+num 6 ≐ l+two) (.eqRefl _)).eqTrans
        ((pw_add two l two).eqTrans (congrMul (.eqRefl _) (pw_numeral 2 2)))))
  have valueErr := distance_radius_mono _ _ _ _ (num 3) U (unit_positive s) hU
    (by ipra_rw [sRead]; ipra_le!) divided
  have payDelta : Γ ⊢[PRAAx] le ((num 34*(D*D)*X+(two*((B*B)*unit p+num 14*(D*D)))*(one+B))*U)
      (two*(D*unit p)) := by
    ipra_le! with
      [mul_le_mul_left D (clocks_pays_prefix (Γ := Γ) r q J b p (le_trans (le_add_right _ _) (le_add_left _ _))),
       mul_le_mul_right (unit p) (mesh_pays_prefix (Γ := Γ) r q J b)] using [rowCost]
  have rawErr := distance_radius_mono _ _ _ _ two U (positive_product _ _ hD (unit_positive p)) hU payDelta
    (retained_prefix_step q o c K p a b j (b*H) b D B X hq ho (by ipra_le! using [c])
      smallP hb (le_of_lt ha) hb hD (le_refl _) (cutoff_bits_le_step r q J b) (le_add_left _ _))
  have logErr := negative_distance _ _ _ _ hU
    (distance_congr (.eqRefl _) (sample_at l q o a b j (b*H) b one).eqSymm (.eqRefl _) (.eqRefl _)
      (RawCharacterFractionalLogPrefixAgreement.prefix_against_name l X q o c K p p a b j (b*H) b one
        (.andI hq (.andI ho (.andI hb (.andI ha hb)))) (euler b hb) (cutoff_pays_log r q J b)
        (by ipra_le! using [c]) (by ipra_le! using [K, costs]) (by ipra_le! using [p, costs])
        (by ipra_le! using [p, costs])))
  have chartErr := distance_symmetric _ _ _ _ hU
    (distance_radius_mono _ _ _ _ one U hD hU (by ipra_le! with [mesh_pays_chart (Γ := Γ) r q J b])
      (forward_difference_against_derivative q o J k a b H j D hq ho hb (le_of_lt ha) h3 hj hH hD))
  have hU16 : Γ ⊢[PRAAx] U ≐ unit r * num 16 :=
    (pw_add two r (num 4)).eqTrans (congrMul (.eqRefl _) (pw_numeral 2 4))
  exact distance_radius_mono _ _ _ _ one (unit r) hU (unit_positive r) (by ipra_rw [hU16]; ipra_le!)
    (distance_triangle_same _ _ _ _ _ _ hU chartErr
      (distance_triangle_same _ _ _ _ _ _ hU valueErr (distance_triangle_same _ _ _ _ _ _ hU rawErr logErr)))

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.StageOneOverlapDerivative
