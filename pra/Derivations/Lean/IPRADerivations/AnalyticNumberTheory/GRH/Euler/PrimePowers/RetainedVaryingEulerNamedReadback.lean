import IPRADerivations.AnalyticNumberTheory.GRH.Euler.PrimePowers.RetainedVaryingEulerProduct
import IPRADerivations.AnalyticNumberTheory.GRH.Evaluators.CharacterSamples.RawCharacterFractionalLogPrefixAgreement
import IPRADerivations.AnalyticNumberTheory.GRH.Evaluators.CharacterSamples.RawCharacterFractionalNameAgreement
import IPRADerivations.Analysis.RationalArithmetic.OrderBounds.GaussianRationalWeightedApartness

/-! Identify the finite prime-power sum with the quotient of the actual
fractional logarithmic and unweighted observations. -/

set_option autoImplicit false
set_option maxHeartbeats 625000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.RetainedVaryingEulerNamedReadback

open_ipra
open LeanProofs.IPRA.Analysis
open GaussianCoefficientNameBounds (unit unit_positive)
open GaussianRationalHorner (positive_product qzero)
open GaussianRationalMetric (bounded distanceBounded)
open GaussianRationalLowerBounds (lower lower_congr)
open GaussianRationalQuotientPerturbation (quotient quotient_distance)
open GaussianRationalReciprocal (bound_congr)
open GaussianRationalPowerAlgebra (qmul_commutative)
open GaussianRationalSyntheticDivision (qmul_congr qmul_zero_left)
open GaussianRationalDistanceOrder (distance_congr distance_radius_mono)
open GaussianRationalFiniteSum (sum sum_singleton sum_canonical sum_index_congr)
open CharacterRootPhaseCutoffs (phasePrecisionFloor)
open RawCharacterFractionalLogName (tailIndex observationClock characterClock)
open RawCharacterFractionalLogTail (stage strideBudget finite_tail_at_gap)
open RetainedVaryingEulerCutoffClock (cutoffClock clock_accepts_floor)
open RetainedVaryingEulerProduct (eulerHead dirichletHead logarithmicHead errorNumerator errorDenominator
  threshold dirichlet_head_readback euler_near_quotient)
open RetainedPrimePowerEulerLine (source)
open RawCharacterPrunedSampling (shortPrefix)

variable {n : ℕ} {Γ : List (Fm PTm n)}

private theorem first_row_zero (q o c l K p a b gapDen u v den : PTm n) (hq : Γ ⊢[PRAAx] le one q) :
    Γ ⊢[PRAAx] logarithmicHead q o c l K p a b u v den (stage zero one gapDen) ≐ qzero := by
  let x := RawCharacterFractionalLogWeight.data q o c K p l a b u v den one
  let f := RawCharacterFractionalLogWeight.body
  have stageOne : Γ ⊢[PRAAx] stage zero one gapDen ≐ one :=
    (congrAp2 powF (zero_mul _) (.eqRefl _)).eqTrans (pw_zero two)
  have body := RawCharacterFractionalLogWeight.body_at q o c K p l a b u v den one zero hq
  have log := RawCharacterFractionalLogWeight.first_term (Γ := Γ) q o c K p l one a b u v den
  have eq := body.eqTrans (log.eqTrans ((qmul_congr (.eqRefl _)
    (RetainedSampledIntegerLogarithm.log_one l)).eqTrans
    ((qmul_commutative _ _).eqTrans (qmul_zero_left _))))
  exact (sum_index_congr f stageOne (.eqRefl x)).eqTrans
    (GaussianRationalFiniteSum.sum_singleton f x eq GaussianRationalSyntheticDivision.qzero_canonical)

/-- A fixed positive gap bounds the actual first logarithmic name at every precision. -/
theorem logarithmic_name_bound_at_gap (s q o a b gapDen u v den : PTm n)
    (hs : Γ ⊢[PRAAx] RawCharacterFractionalLogName.source q o a b den)
    (hGapDen : Γ ⊢[PRAAx] le one gapDen)
    (hGap : Γ ⊢[PRAAx] RawCharacterDyadicRate.gap gapDen a b) :
    Γ ⊢[PRAAx] bounded
      (ap2 RawCharacterFractionalLogName.nameF s (RawCharacterFractionalLogName.data q o a b u v den one))
      (two*strideBudget one gapDen) one := by
  let g := observationClock s one b
  let c := characterClock g
  let r := tailIndex s one b
  let A := stage r one b
  let D := A*RawCharacterFractionalLogRetiming.rowBudget (r*RawCharacterFractionalLogWeight.stride one b) one
  have hSeven : Γ ⊢[PRAAx] le (num 7) g :=
    le_trans (le_add_right (num 7) D) (le_add_left (num 7+D) (succ s))
  have hEuler : Γ ⊢[PRAAx] source q o c g den :=
    .andI hs.andE₁ (.andI hs.andE₂.andE₁ (.andI (le_add_right _ _) (.andI hSeven hs.andE₂.andE₂.andE₂.andE₂)))
  have stageOne : Γ ⊢[PRAAx] stage zero one gapDen ≐ one :=
    (congrAp2 powF (zero_mul _) (.eqRefl _)).eqTrans (pw_zero two)
  have begin : Γ ⊢[PRAAx] le (stage zero one gapDen) A :=
    le_congr stageOne.eqSymm (.eqRefl _) (unit_positive _)
  have tail := finite_tail_at_gap A zero q o c g g g a b gapDen u v den one
    hEuler hs.andE₂.andE₂.andE₁ hGapDen hGap begin
  have toZero := distance_congr (.eqRefl _)
    (first_row_zero q o c g g g a b gapDen u v den hs.andE₁) (.eqRefl _) (pw_zero two) tail
  have actual := bound_congr (GaussianRationalReconstruction.qsub_zero_right _
    (sum_canonical RawCharacterFractionalLogWeight.body A (RawCharacterFractionalLogWeight.data q o c g g g a b u v den one)))
    (.eqRefl _) (.eqRefl _) toZero
  exact bound_congr (RawCharacterFractionalLogName.sample_at s q o a b u v den one).eqSymm (.eqRefl _) (.eqRefl _) actual

/-- The positive gap supplied by the denominator bounds the first logarithmic name. -/
theorem logarithmic_name_bound (s q o a b u v den : PTm n)
    (hs : Γ ⊢[PRAAx] RawCharacterFractionalLogName.source q o a b den) :
    Γ ⊢[PRAAx] bounded
      (ap2 RawCharacterFractionalLogName.nameF s (RawCharacterFractionalLogName.data q o a b u v den one))
      (two*strideBudget one b) one := by
  have ha := hs.andE₂.andE₂.andE₂.andE₁
  have hGap : Γ ⊢[PRAAx] RawCharacterDyadicRate.gap b a b :=
    .andI (le_of_lt ha) (le_congr (mul_comm b (succ b)) (.eqRefl _) (mul_le_mul_left b ha))
  exact logarithmic_name_bound_at_gap s q o a b b u v den hs hs.andE₂.andE₂.andE₁ hGap

private theorem char_mono {x y : PTm n} (h : Γ ⊢[PRAAx] le x y) :
    Γ ⊢[PRAAx] le (characterClock x) (characterClock y) :=
  add_le_add_left _ (add_le_add_right _ h)

/-- The actual Euler head is close to the quotient of independently
scheduled original names, with an explicit charge for the raw margin. -/
theorem euler_near_named_quotient (s X q o c floor p a b u v den E D : PTm n)
    (hs : Γ ⊢[PRAAx] source q o c p den) (hb : Γ ⊢[PRAAx] le one b) (ha : Γ ⊢[PRAAx] lt b a)
    (hE : Γ ⊢[PRAAx] le one E) (hX : Γ ⊢[PRAAx] le (threshold b E) X)
    (hX0 : Γ ⊢[PRAAx] le (stage (tailIndex s zero b) zero b) X)
    (hX1 : Γ ⊢[PRAAx] le (stage (tailIndex s one b) one b) X)
    (hFloor : Γ ⊢[PRAAx] le p floor) (hC : Γ ⊢[PRAAx] le (characterClock p) c)
    (hP0 : Γ ⊢[PRAAx] le (observationClock s zero b) p)
    (hP1 : Γ ⊢[PRAAx] le (observationClock s one b) p)
    (hD : Γ ⊢[PRAAx] le one D) (hPrec : Γ ⊢[PRAAx] le (two*D) (unit s))
    (hRaw : Γ ⊢[PRAAx] lower (shortPrefix X q o c (cutoffClock X floor p a b u v den) p a b u v den) one D) :
    let K := cutoffClock X floor p a b u v den
    let V := ap2 RawCharacterFractionalLogName.nameF s (RawCharacterFractionalLogName.data q o a b u v den zero)
    let U := ap2 RawCharacterFractionalLogName.nameF s (RawCharacterFractionalLogName.data q o a b u v den one)
    let M := two*strideBudget one b
    Γ ⊢[PRAAx] distanceBounded (eulerHead q o c p K p a b u v den X) (quotient U V)
      ((D*errorNumerator X p p E)*unit s+(one*D+M*(D*(two*D)*one))*errorDenominator p p E)
      (errorDenominator p p E*unit s) := by
  let K := cutoffClock X floor p a b u v den
  let L := dirichletHead q o c p K p a b u v den X
  let T := logarithmicHead q o c p K p a b u v den X
  let V := ap2 RawCharacterFractionalLogName.nameF s (RawCharacterFractionalLogName.data q o a b u v den zero)
  let U := ap2 RawCharacterFractionalLogName.nameF s (RawCharacterFractionalLogName.data q o a b u v den one)
  have hU := unit_positive (Γ := Γ) s
  have hq := hs.andE₁
  have src : Γ ⊢[PRAAx] RawCharacterFractionalLogName.source q o a b den :=
    .andI hq (.andI hs.andE₂.andE₁ (.andI hb (.andI ha hs.andE₂.andE₂.andE₂.andE₂)))
  have hK : Γ ⊢[PRAAx] le p K := le_trans hFloor (clock_accepts_floor X floor p a b u v den)
  have hPhase : Γ ⊢[PRAAx] le (phasePrecisionFloor p) c := le_trans (le_add_left _ _) hC
  have eqRaw := dirichlet_head_readback q o c p K p a b u v den X hq
  have hL : Γ ⊢[PRAAx] lower L one D := lower_congr eqRaw.eqSymm (.eqRefl _) (.eqRefl _) hRaw
  have value : Γ ⊢[PRAAx] distanceBounded L V one (unit s) :=
    distance_congr eqRaw.eqSymm (RawCharacterFractionalLogName.sample_at s q o a b u v den zero).eqSymm
      (.eqRefl _) (.eqRefl _)
      (RawCharacterFractionalNameAgreement.prefix_against_name s X q o c K p a b u v den src hs hX0
        (le_trans (char_mono hP0) hC) (le_trans hP0 hK) hP0)
  have logValue : Γ ⊢[PRAAx] distanceBounded T U one (unit s) :=
    distance_congr (.eqRefl _) (RawCharacterFractionalLogName.sample_at s q o a b u v den one).eqSymm
      (.eqRefl _) (.eqRefl _)
      (RawCharacterFractionalLogPrefixAgreement.prefix_against_name s X q o c K p p a b u v den one src hs hX1
        (le_trans (char_mono hP1) hC) (le_trans hP1 hK) hP1 hP1)
  have h2D := positive_product two D Common.one_le_two hD
  have small := distance_radius_mono _ _ _ _ _ _ hU h2D (le_congr (one_mul _).eqSymm (one_mul _).eqSymm hPrec) value
  have hV : Γ ⊢[PRAAx] lower V one (two*D) :=
    GaussianRationalWeightedApartness.lower_after_relative_error L V one D one hD (le_refl _) hL
      (distance_congr (.eqRefl _) (.eqRefl _) (one_mul _).eqSymm (.eqRefl _) small)
  have compare := quotient_distance T U L V one one D (two*D) (two*strideBudget one b) (unit s)
    hD h2D hU hL hV (logarithmic_name_bound s q o a b u v den src) logValue value
  have hErr := positive_product E (unit p*unit p) hE (positive_product _ _ (unit_positive p) (unit_positive p))
  exact GaussianReconstructionRoots.distance_triangle _ _ _ _ _ _ _ hErr hU
    (euler_near_quotient q o c p floor p a b u v den X E D hs hb ha hPhase hE hX hD hRaw) compare

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.RetainedVaryingEulerNamedReadback
