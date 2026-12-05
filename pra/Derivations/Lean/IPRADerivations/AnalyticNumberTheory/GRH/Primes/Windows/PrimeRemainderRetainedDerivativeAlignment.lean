import IPRADerivations.AnalyticNumberTheory.GRH.Primes.Windows.PrimeRemainderRealPrefixStep
import IPRADerivations.AnalyticNumberTheory.GRH.Primes.Windows.PrimeRemainderRetainedDerivativeClock
import IPRADerivations.AnalyticNumberTheory.GRH.Primes.Windows.PrimeRemainderRetainedRateTail
import IPRADerivations.AnalyticNumberTheory.GRH.Euler.PrimePowers.RetainedEulerOrdinateRecoding

/-! The actual retained Taylor derivative and the negative first
logarithmic Dirichlet moment agree at variable strict-right real queries. -/

set_option autoImplicit false
set_option maxHeartbeats 1200000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.PrimeRemainderRetainedDerivativeAlignment

open_ipra
open LeanProofs.IPRA.Analysis
open ChangedLevelPrimePrefix (source_row subst_prefixData)
open GaussianCoefficientNameBounds (unit unit_positive)
open GaussianDominantPairAlgebra (radius_bounded)
open GaussianNamedDifference (difference_distance negative_distance)
open GaussianRationalDistanceOrder (distance_congr distance_radius_mono distance_symmetric distance_triangle_same)
open GaussianRationalFiniteSum (sum_congr_bounded)
open GaussianRationalHorner (positive_product)
open GaussianRationalMetric (distanceBounded qnegative)
open GaussianRationalRoundedPower (distance_mul_left_one)
open GaussianRationalSyntheticDivision (qmul_congr)
open GeneratedExponentTables (count)
open PrimeRemainderRealPrefixStep (retained_prefix_step)
open PrimeRemainderRealWeightStep (weightFloor)
open PrincipalRightRawDifference (adjacentQuotient)
open PrimeRemainderRetainedDerivativeClock
  (clocks_pays_prefix cutoff cutoffBits cutoff_bits_le_step cutoff_pays_log logPrecision mesh_pays_chart
   mesh_pays_prefix precisionFloor rate rowCost shell stepDen stepExponent valuePrecision value_tail_pays)
open PrimeRemainderRetainedRateTail (prefix_against_value_name)
open PrimeRemainderRetainedRealChart
  (derivative forward_chart_guard forward_difference_against_derivative forward_right_guard stepCost
   value_against_name vertex)
open RawCharacterDyadicRate (gap)
open RawCharacterFractionalLogName (characterClock data nameF observationClock sample_at source tailIndex)
open RawCharacterFractionalLogTail (stage)
open RawCharacterPrunedSampling (shortPrefix)
open RetainedTaylorEvaluationName (clock scheduled)

variable {n : ℕ} {Γ : List (Fm PTm n)}

private theorem real_prefix_scaled (X q o c K p a b den D : PTm n)
    (hq : Γ ⊢[PRAAx] le one q) (hden : Γ ⊢[PRAAx] le one den) (hD : Γ ⊢[PRAAx] le one D) :
    Γ ⊢[PRAAx] shortPrefix X q o c K p a b zero zero den ≐
      shortPrefix X q o c K p a b zero zero (den*D) := by
  let P := CorrectedCharacterWeightedTail.body
  change Γ ⊢[PRAAx] GaussianRationalFiniteSum.sum P X (ChangedLevelPrimePrefix.prefixData q o c K p a b zero zero den) ≐
    GaussianRationalFiniteSum.sum P X (ChangedLevelPrimePrefix.prefixData q o c K p a b zero zero (den*D))
  refine GaussianRationalFiniteSum.sum_congr_bounded P P X _ _ (.allI (.impI ?_))
  let sh (u : PTm n) := Syn.shift u
  let i : PTm (n+1) := var 0
  let Δ := lt i (sh X) :: Γ.map Fm.shift
  have qp : Δ ⊢[PRAAx] sh q ≐ succ (pred (sh q)) := Common.pos_of_one_le (Order.shift_one_le hq).wk
  have first := source_row (sh q) (sh o) (sh c) (sh K) (sh p) (sh a) (sh b) zero zero (sh den) i qp
  have last := source_row (sh q) (sh o) (sh c) (sh K) (sh p) (sh a) (sh b) zero zero (sh den*sh D) i qp
  have shift := RetainedEulerOrdinateRecoding.weighted_phase_scaled (Γ := Δ) (sh K) (sh p) (sh a) (sh b)
    zero zero (sh den) (sh D) (succ i) (Order.shift_one_le hden).wk (Order.shift_one_le hD).wk
  have changeOrdinate : Δ ⊢[PRAAx] ComplexQuarticVariation.weightedPhase (sh K) (sh p) (sh a) (sh b)
      (zero*sh D) (zero*sh D) (sh den*sh D) (succ i) ≐
      ComplexQuarticVariation.weightedPhase (sh K) (sh p) (sh a) (sh b)
        zero zero (sh den*sh D) (succ i) := by
    ipra_congr (ComplexQuarticVariation.weightedPhase (var 0) (var 1) (var 2) (var 3)
      (var 4) (var 5) (var 6) (var 7) : PTm 8)
      with [.eqRefl _, .eqRefl _, .eqRefl _, .eqRefl _, zero_mul _, zero_mul _, .eqRefl _, .eqRefl _]
  simpa only [P,sh,Δ,i,Syn.shift,subst_prefixData,PTm.subst_mul,PTm.subst_zero] using
    first.eqTrans ((qmul_congr (.eqRefl _) (shift.eqTrans changeOrdinate)).eqTrans last.eqSymm)

private theorem value_against_prefix (q o J k a b R X t s c K p M : PTm n)
    (hq : Γ ⊢[PRAAx] le one q) (ho : Γ ⊢[PRAAx] lt o (count q))
    (hb : Γ ⊢[PRAAx] le one b) (ha : Γ ⊢[PRAAx] lt b a) (h4 : Γ ⊢[PRAAx] le a (num 4*b))
    (hg : Γ ⊢[PRAAx] gap R a b) (hR : Γ ⊢[PRAAx] le one R)
    (hs : Γ ⊢[PRAAx] RetainedPrimePowerEulerLine.source q o c p b)
    (hk : Γ ⊢[PRAAx] le (clock s) k)
    (hX : Γ ⊢[PRAAx] X ≐ GaussianDyadicRowTail.cutoff R t)
    (hM : Γ ⊢[PRAAx] le X M) (hM' : Γ ⊢[PRAAx] le (stage (tailIndex s zero b) zero b) M)
    (hC : Γ ⊢[PRAAx] le (characterClock (observationClock s zero b)) c)
    (hK : Γ ⊢[PRAAx] le (observationClock s zero b) K) (hP : Γ ⊢[PRAAx] le (observationClock s zero b) p)
    (pay : Γ ⊢[PRAAx] le ((two*(two*unit R))*unit s) (unit t)) :
    Γ ⊢[PRAAx] distanceBounded (scheduled q o J k (vertex J a b))
      (shortPrefix X q o c K p a b zero zero b) (num 5) (unit s) := by
  let V := unit s
  let U := unit t
  let C := two*(two*unit R)
  have hU := unit_positive (Γ := Γ) t
  have hV := unit_positive (Γ := Γ) s
  have hsource : Γ ⊢[PRAAx] source q o a b b := .andI hq (.andI ho (.andI hb (.andI ha hb)))
  have raw := prefix_against_value_name s t M q o c K p a b zero zero b R hsource hs hg hR
    (le_congr hX (.eqRefl _) hM) hM' hC hK hP
  have read : Γ ⊢[PRAAx] shortPrefix (GaussianDyadicRowTail.cutoff R t) q o c K p a b zero zero b ≐
      shortPrefix X q o c K p a b zero zero b := by
    unfold shortPrefix CorrectedCharacterScheduledTail.rawFiniteValue
    exact GaussianRationalFiniteSum.sum_index_congr _ hX.eqSymm (.eqRefl _)
  have budget : Γ ⊢[PRAAx] le ((C*V+U)*V) (two*(U*V)) :=
    le_congr (.eqRefl _) (by ipra_ring) (mul_le_mul_right V (Common.add_le_add pay (le_refl U)))
  have near := distance_radius_mono _ _ _ _ two V (positive_product _ _ hU hV) hV budget
    (distance_congr read (.eqRefl _) (.eqRefl _) (.eqRefl _) raw)
  have chart := value_against_name s k q o J a b hq ho hb ha h4 hk
  exact distance_congr (.eqRefl _) (.eqRefl _) (by ipra_ring) (.eqRefl _)
    (distance_triangle_same _ _ _ _ _ _ hV chart (distance_symmetric _ _ _ _ hV near))

def derivativeStage (r q J b : PTm n) : PTm n := clock (valuePrecision r q J b)

private theorem cut_gap (a b : PTm n) (ha : Γ ⊢[PRAAx] lt b a) : Γ ⊢[PRAAx] gap (rate b) a b := by
  let R := rate b
  have hR : Γ ⊢[PRAAx] le b R := le_congr (one_mul _) (.eqRefl _) (mul_le_mul_right b Common.one_le_two)
  have pay : Γ ⊢[PRAAx] le (succ R*b) (R*succ b) :=
    le_congr (by ipra_ring) (by ipra_ring) (add_le_add_left (R*b) hR)
  exact .andI (le_of_lt ha) (le_trans pay (mul_le_mul_left R ha))

private theorem forward_gap (R a b D : PTm n) (h : Γ ⊢[PRAAx] gap R a b) :
    Γ ⊢[PRAAx] gap R (a*D+b) (b*D) := by
  have left := le_trans (mul_le_mul_right D h.andE₁) (le_add_right (a*D) b)
  have right : Γ ⊢[PRAAx] le (succ R*(b*D)) (R*(a*D+b)) :=
    le_trans (le_congr (by ipra_ring) (.eqRefl _) (mul_le_mul_right D h.andE₂))
      (le_congr (.eqRefl _) (by ipra_ring) (le_add_right (R*a*D) (R*b)))
  exact .andI left right

/-- Every sufficiently late original retained Taylor polynomial has the
negative first logarithmic Dirichlet moment as its physical derivative,
at any strict-right real rational query a/b in the original chart. -/
theorem derivative_against_log_name (r q o J k a b : PTm n)
    (hq : Γ ⊢[PRAAx] le one q) (ho : Γ ⊢[PRAAx] lt o (count q)) (hb : Γ ⊢[PRAAx] le one b)
    (ha : Γ ⊢[PRAAx] lt b a) (h3 : Γ ⊢[PRAAx] le a (num 3*b))
    (hk : Γ ⊢[PRAAx] le (derivativeStage r q J b) k) :
    Γ ⊢[PRAAx] distanceBounded (derivative q o J k a b)
      (qnegative (ap2 nameF (logPrecision r) (data q o a b zero zero b one))) one (unit r) := by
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
  have h4 := le_trans h3 (mul_le_mul_right b (le_succ_self (num 3)))
  have get0 : Γ ⊢[PRAAx] le v0 costs := le_trans (le_add_right _ _) (le_add_right _ _)
  have get1 : Γ ⊢[PRAAx] le v1 costs := le_trans (le_add_left _ _) (le_add_right _ _)
  have getL : Γ ⊢[PRAAx] le vL costs := le_add_left _ _
  have char0 : Γ ⊢[PRAAx] le (characterClock v0) c :=
    le_trans (le_add_right _ _) (le_trans (le_add_right _ _) (le_add_right _ _))
  have char1 : Γ ⊢[PRAAx] le (characterClock v1) c :=
    le_trans (le_add_left _ _) (le_trans (le_add_right _ _) (le_add_right _ _))
  have charL : Γ ⊢[PRAAx] le (characterClock vL) c := le_trans (le_add_left _ _) (le_add_right _ _)
  have pclock : Γ ⊢[PRAAx] le costs p := le_add_right _ _
  have Kclock : Γ ⊢[PRAAx] le costs K := le_add_right _ _
  have smallP : Γ ⊢[PRAAx] le (num 7) p := le_trans (le_add_left _ _) (le_add_left _ _)
  have charFloor : Γ ⊢[PRAAx] le (num 552) c := le_add_left _ _
  have euler (d : PTm n) (h : Γ ⊢[PRAAx] le one d) : Γ ⊢[PRAAx] RetainedPrimePowerEulerLine.source q o c p d :=
    .andI hq (.andI ho (.andI charFloor (.andI smallP h)))
  have bridge0 := value_against_prefix q o J k a b R X t s c K p M0 hq ho hb ha h4
    (cut_gap a b ha) hR (euler b hb) hk (.eqRefl _) (le_add_right _ _) (le_add_left _ _)
    char0 (le_trans get0 Kclock) (le_trans get0 pclock) (value_tail_pays r q J b)
  have bridge1 := value_against_prefix q o J k A T R X t s c K p M1 hq ho hT hA hA4
    (forward_gap R a b D (cut_gap a b ha)) hR (euler T hT) hk (.eqRefl _) (le_add_right _ _) (le_add_left _ _)
    char1 (le_trans get1 Kclock) (le_trans get1 pclock) (value_tail_pays r q J b)
  have bridge1' := distance_congr (.eqRefl _) (real_prefix_scaled X q o c K p A T b D hq hb hD).eqSymm
    (.eqRefl _) (.eqRefl _) bridge1
  have divide := difference_distance _ _ _ _ (num 5) (num 5) (unit s) (unit_positive s) bridge1' bridge0
  have divided := distance_mul_left_one (unit_positive s) (radius_bounded D one (le_refl _)) divide
  have sRead : Γ ⊢[PRAAx] unit s ≐ D*(U*num 4) := by
    have tail : Γ ⊢[PRAAx] unit (r+num 6) ≐ U*num 4 :=
      (congrAp2 powF (by unfold l logPrecision; ipra_ring : Γ ⊢[PRAAx] r+num 6 ≐ l+two) (.eqRefl _)).eqTrans
        ((pw_add two l two).eqTrans (congrMul (.eqRefl _) (pw_numeral 2 2)))
    exact (pw_add two (stepExponent r q J b) (r+num 6)).eqTrans (congrMul (.eqRefl _) tail)
  have readValue : Γ ⊢[PRAAx] (num 3*unit s) ≐ D*U*num 12 :=
    (congrMul (.eqRefl _) sRead).eqTrans (by ipra_ring)
  have payValue : Γ ⊢[PRAAx] le ((D*(num 5+num 5))*U) (num 3*unit s) :=
    le_congr (by ipra_ring) readValue.eqSymm
      (mul_le_mul_left (D*U) (le_of_eq_add (d := two) (by ipra_ring) : Γ ⊢[PRAAx] le (num 10) (num 12)))
  have valueErr := distance_radius_mono _ _ _ _ (num 3) U (unit_positive s) hU payValue divided
  have raw := retained_prefix_step q o c K p a b zero zero b D B X hq ho charFloor smallP hb (le_of_lt ha)
    hb hD (le_refl _) (cutoff_bits_le_step r q J b) (le_add_left _ _)
  have payDelta : Γ ⊢[PRAAx] le ((num 34*(D*D)*X+(two*((B*B)*unit p+num 14*(D*D)))*(one+B))*U)
      (two*(D*unit p)) := by
    have clk : Γ ⊢[PRAAx] le (D*rowCost X B*U) (unit p) :=
      clocks_pays_prefix r q J b p (le_trans (le_add_right _ _) (le_add_left _ _))
    have mesh : Γ ⊢[PRAAx] le (two*(B*B)*(one+B)*U) D := mesh_pays_prefix r q J b
    have first := mul_le_mul_left D clk
    have second := mul_le_mul_right (unit p) mesh
    exact le_congr (by unfold rowCost; ipra_ring) (by ipra_ring) (Common.add_le_add first second)
  have rawErr := distance_radius_mono _ _ _ _ two U (positive_product _ _ hD (unit_positive p)) hU payDelta raw
  have sampled := RawCharacterFractionalLogPrefixAgreement.prefix_against_name l X q o c K p p a b zero zero b one
    (.andI hq (.andI ho (.andI hb (.andI ha hb)))) (euler b hb) (cutoff_pays_log r q J b)
    charL (le_trans getL Kclock) (le_trans getL pclock) (le_trans getL pclock)
  have logErr := negative_distance _ _ _ _ hU
    (distance_congr (.eqRefl _) (sample_at l q o a b zero zero b one).eqSymm (.eqRefl _) (.eqRefl _) sampled)
  have derivativeErr := forward_difference_against_derivative q o J k a b D hq ho hb (le_of_lt ha) h3 hD
  have chartErr := distance_symmetric _ _ _ _ hU
    (distance_radius_mono _ _ _ _ one U hD hU
      (le_congr (.eqRefl _) (one_mul D).eqSymm (mesh_pays_chart r q J b)) derivativeErr)
  have total := distance_triangle_same _ _ _ _ _ _ hU chartErr
    (distance_triangle_same _ _ _ _ _ _ hU valueErr (distance_triangle_same _ _ _ _ _ _ hU rawErr logErr))
  have pay : Γ ⊢[PRAAx] le ((one+(num 3+(two+one)))*unit r) (one*U) := by
    have e : Γ ⊢[PRAAx] (one+(num 3+(two+one))) ≐ num 7 := by ipra_ring
    exact le_congr (congrMul e.eqSymm (.eqRefl _))
      ((congrMul (pw_numeral 2 4).eqSymm (.eqRefl _)).eqTrans
        ((mul_comm _ _).eqTrans ((pw_add two r (num 4)).eqSymm.eqTrans (one_mul U).eqSymm)))
      (mul_le_mul_right (unit r) (le_of_eq_add (d := num 9) (by ipra_ring)))
  exact distance_radius_mono _ _ _ _ one (unit r) hU (unit_positive r) pay total

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.PrimeRemainderRetainedDerivativeAlignment
