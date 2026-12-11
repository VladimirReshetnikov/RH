import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TwistThetaOrdinaryDirichletPrefix
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TwistThetaOrdinaryDirichletCofinal
import IPRADerivations.AnalyticNumberTheory.GRH.Evaluators.Shared.RetainedWideEvaluatorAgreement

/-! Identify the ordinary Mellin coefficient prefix with the native
Taylor value, paying the actual character's finite Dirichlet tail. -/

set_option autoImplicit false
set_option maxHeartbeats 900000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TwistThetaOrdinaryDirichletTarget

open_ipra
open LeanProofs.IPRA.Analysis
open CharacterHalfTurnReadback (halfTurnClock)
open CharacterRootPhaseCutoffs (phasePrecisionFloor)
open GaussianCoefficientNameBounds (unit unit_positive subst_unit)
open GaussianEulerIntegrandName (powerF powerData power_regular)
open GaussianGammaEulerHeadShift (shifted subst_shifted)
open GaussianNameEquivalence (cross_at cross_symm point_at_later)
open GaussianRationalDistanceOrder (distance_congr distance_radius_mono distance_radius_mono_den
  distance_symmetric distance_triangle_same)
open GaussianRationalMetric (distanceBounded)
open GaussianRootSchedule (binaryLength binary_length_correct)
open GeneratedExponentTables (indexOfRaw)
open PrimeRemainderLegendrePacket (legendreRaw)
open RawCharacterPrunedSampling (inputPrecision comparisonCost shortCutoff shortPrefix name_against_prefix)
open RawCharacterRealWeightAgreement (rawClock)
open RawCharacterWeightedPhaseAgreement (coordinate)
open TwistCharacterPowerBound (dyadicExponent dyadic_guards)
open TwistThetaOrdinaryDirichletCofinal (arbitrary_cutoff_distance)
open TwistThetaOrdinaryDirichletPrefix (powerPrefix power_row weight_prefix_distance original_prefix_distance)
open TwistThetaOrdinaryDirichletTail (weightedPrefix)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def quarterIndex (N : PTm n) : PTm n := half (dyadicExponent N)

/-- An exact power of four below a positive number, within one band. -/
theorem quarter_band (N : PTm n) (hN : Γ ⊢[PRAAx] le one N) :
    let u := quarterIndex N
    Γ ⊢[PRAAx] le (unit (two*u)) N ⋏ le N (unit (two*succ u)) := by
  intro u
  let e := dyadicExponent N
  have eq : Γ ⊢[PRAAx] e ≐ two*u+par e := half_par e
  have hpar : Γ ⊢[PRAAx] le (par e) one := by
    ipra_rcases par_cases e as even | odd
    · exact le_congr even.eqSymm (.eqRefl _) (zero_le one)
    · exact le_congr odd.eqSymm (.eqRefl _) (le_refl one)
  have guards := dyadic_guards N (Common.pos_of_one_le hN)
  have low : Γ ⊢[PRAAx] le (two*u) e := le_congr (.eqRefl _) eq.eqSymm (le_add_right _ _)
  have step : Γ ⊢[PRAAx] succ (two*u+one) ≐ two*succ u := by ipra_ring
  have high : Γ ⊢[PRAAx] le (succ e) (two*succ u) :=
    le_congr (congrSucc eq).eqSymm step (Common.succ_le_succ (add_le_add₂ (le_refl (two*u)) hpar))
  have upper : Γ ⊢[PRAAx] le N (unit (succ e)) :=
    le_congr (.eqRefl _) ((pw_succ two e).eqTrans (mul_comm _ _)).eqSymm guards.andE₂
  exact .andI (le_trans (GaussianExponentialReference.unit_monotone low) guards.andE₁)
    (le_trans upper (GaussianExponentialReference.unit_monotone high))

/-- Retiming the literal Mellin power prefix uses just the regularity
of each original reciprocal-time power. -/
theorem power_prefix_later (N d p r w B : PTm n)
    (hB : Γ ⊢[PRAAx] le one B) (late : Γ ⊢[PRAAx] le r p) :
    Γ ⊢[PRAAx] distanceBounded (powerPrefix N d p w B) (powerPrefix N d r w B) (N*two) (unit r) := by
  ipra_qsum_dist [_hi] with [hB, late] using [powerPrefix, TwistThetaOrdinaryDirichletPrefix.subst_powerData]
  ipra_scope i sh Δ
  let z := shifted (shifted (sh w) (sh B)) (sh B)
  let m := succ i
  have reg := power_regular z (sh B) one m (.andI hB (.andI (le_refl one) (Common.one_le_succ i)))
  have compare := point_at_later powerF (powerData z (sh B) one m) (sh r) (sh p) reg late
  have prod := GaussianRationalRoundedPower.multiply_distance_bound _ _ _ _ _ (unit_positive (sh r))
    (TwistThetaOriginalTruncation.character_unit (sh d) m) compare
  exact distance_congr (power_row i (sh d) (sh p) (sh w) (sh B)).eqSymm
    (power_row i (sh d) (sh r) (sh w) (sh B)).eqSymm (.eqRefl _) (.eqRefl _) prod

def observationClock (d R D : PTm n) : PTm n := binaryLength ((comparisonCost d R+num 3)*D)

/-- Compare the identical fixed coefficient prefix with the actual
original raw evaluator. The two paid radii are the Legendre tail and
the earlier Mellin phase precision. -/
theorem power_prefix_to_name
    (N d r w B a b tpos tneg den R D u : PTm n)
    (hp : Γ ⊢[PRAAx] Primes.prime d) (odd : Γ ⊢[PRAAx] par d ≐ one)
    (hB : Γ ⊢[PRAAx] le one B) (hD : Γ ⊢[PRAAx] le one D)
    (align : Γ ⊢[PRAAx] GaussianEulerIntegrandName.coefficient (shifted (shifted w B) B) B ≐ coordinate a b tpos tneg den)
    (lo : Γ ⊢[PRAAx] le (unit (two*u)) N) (hi : Γ ⊢[PRAAx] le N (unit (two*succ u)))
    (hRs : Γ ⊢[PRAAx] le R (unit (two*u)))
    (tailPay : Γ ⊢[PRAAx] le ((num 4*TwistThetaOrdinaryDirichletCofinal.cost d R)*D) (unit u))
    (rowPay : Γ ⊢[PRAAx] le ((N*num 18)*D) (unit r))
    (raw : Γ ⊢[PRAAx] RawCharacterCauchyName.source d (indexOfRaw d (legendreRaw d)) a b tpos tneg den R) :
    let s := observationClock d R D
    Γ ⊢[PRAAx] distanceBounded (powerPrefix N d r w B)
      (ap2 RawCharacterGrowingWeightName.nameF s
        (RawCharacterGrowingWeightName.data d (indexOfRaw d (legendreRaw d)) a b tpos tneg den R))
      (num 3) D := by
  intro s
  let o := indexOfRaw d (legendreRaw d)
  let L := RawCharacterGrowingWeightName.data d o a b tpos tneg den R
  let t := u+s
  let v := t+quarterIndex d
  let H := shortCutoff d t
  let P := inputPrecision s H
  let p := r+two*v+P
  let K := rawClock p b+P
  let c := halfTurnClock (RawExponentTableProgram.totientT d) P+phasePrecisionFloor P
  have hq := raw.andE₁
  have hb := raw.andE₂.andE₂.andE₁
  have hab := raw.andE₂.andE₂.andE₂.andE₁
  have hden := raw.andE₂.andE₂.andE₂.andE₂.andE₁
  have hR := raw.andE₂.andE₂.andE₂.andE₂.andE₂
  have hst : Γ ⊢[PRAAx] le s t := le_add_left s u
  have huv : Γ ⊢[PRAAx] le u v := le_trans (le_add_right u s) (le_add_right _ _)
  have hvp : Γ ⊢[PRAAx] le (two*v) p := le_trans (le_add_left _ r) (le_add_right _ _)
  have hpr : Γ ⊢[PRAAx] le r p := le_trans (le_add_right r _) (le_add_right _ _)
  have hPp : Γ ⊢[PRAAx] le P p := le_add_left _ _
  have hK : Γ ⊢[PRAAx] le (rawClock p b) K := le_add_right _ _
  have qBand := quarter_band d hq
  have loH : Γ ⊢[PRAAx] le (unit (two*v)) H :=
    le_congr ((congrAp2 powF (by dsimp only [v]; ipra_ring) (.eqRefl two)).eqTrans
      (pw_add two (two*quarterIndex d) (two*t))).eqSymm (.eqRefl _)
      (mul_le_mul_right (unit (two*t)) qBand.andE₁)
  have hiH : Γ ⊢[PRAAx] le H (unit (two*succ v)) :=
    le_congr (.eqRefl _) ((congrAp2 powF (by dsimp only [v]; ipra_ring) (.eqRefl two)).eqTrans
      (pw_add two (two*succ (quarterIndex d)) (two*t))).eqSymm
      (mul_le_mul_right (unit (two*t)) qBand.andE₂)
  have hRH := le_trans hRs (le_trans (GaussianExponentialReference.unit_monotone (mul_le_mul_left two huv)) loH)
  have cutoff := name_against_prefix s t d o c K p a b tpos tneg den R raw hst hRH
    (le_add_left _ _) (le_add_left _ _) hPp
  have rawRows := original_prefix_distance H d c K p a b tpos tneg den P hp odd hden (le_add_right _ _)
  have hP := unit_positive (Γ := Γ) P
  have hs := unit_positive (Γ := Γ) s
  have rawPay : Γ ⊢[PRAAx] le ((H*num 3)*unit s) (num 3*unit P) := by
    have eq : Γ ⊢[PRAAx] unit P ≐ unit s*unit (binaryLength H) := pw_add two s (binaryLength H)
    exact le_congr (by ipra_ring) (congrMul (.eqRefl _) eq.eqSymm)
      (mul_le_mul_left (num 3) (mul_le_mul_left (unit s) (binary_length_correct H).andE₁))
  have names := distance_triangle_same _ _ _ _ _ _ hs cutoff
    (distance_radius_mono _ _ _ _ _ _ hP hs rawPay rawRows)
  have namePay : Γ ⊢[PRAAx] le ((comparisonCost d R+num 3)*D) (unit s) := (binary_length_correct _).andE₁
  have endNear := distance_radius_mono _ _ _ _ one D hs hD (le_congr (.eqRefl _) (one_mul _).eqSymm namePay) names
  have tail := arbitrary_cutoff_distance N H d K p a b tpos tneg den R u v hp odd hb hab hden hR hRs lo hi loH hiH huv hvp
  have tailNear := distance_radius_mono _ _ _ _ one D (unit_positive u) hD
    (le_congr (.eqRefl _) (one_mul _).eqSymm tailPay) tail
  have hU := unit_positive (Γ := Γ) r
  have finite := distance_radius_mono_den hU (GaussianExponentialReference.unit_monotone hpr)
    (weight_prefix_distance N d K p w B a b tpos tneg den hB hb hden hK align)
  have phase := distance_triangle_same _ _ _ _ _ _ hU finite (power_prefix_later N d p r w B hB hpr)
  have phaseNear := distance_radius_mono _ _ _ _ one D hU hD
    (le_congr (by ipra_ring) (one_mul _).eqSymm rowPay) phase
  have join : Γ ⊢[PRAAx] distanceBounded (ap2 RawCharacterGrowingWeightName.nameF s L)
      (powerPrefix N d r w B) ((one+one)+one) D :=
    distance_triangle_same _ _ _ _ _ _ hD
      (distance_triangle_same _ _ _ _ _ _ hD endNear tailNear) phaseNear
  exact distance_congr (.eqRefl _) (.eqRefl _) (by ipra_ring) (.eqRefl _)
    (distance_symmetric _ _ _ _ hD join)

/-- The original retained Taylor evaluator is the limit of the literal
signed coefficient prefix at independent raw and Taylor clocks. -/
theorem power_prefix_to_taylor
    (N d J t r w B a b tpos tneg den R D u : PTm n)
    (hp : Γ ⊢[PRAAx] Primes.prime d) (odd : Γ ⊢[PRAAx] par d ≐ one)
    (hB : Γ ⊢[PRAAx] le one B) (hD : Γ ⊢[PRAAx] le one D)
    (ht : Γ ⊢[PRAAx] le D (unit t))
    (align : Γ ⊢[PRAAx] GaussianEulerIntegrandName.coefficient (shifted (shifted w B) B) B ≐ coordinate a b tpos tneg den)
    (lo : Γ ⊢[PRAAx] le (unit (two*u)) N) (hi : Γ ⊢[PRAAx] le N (unit (two*succ u)))
    (hRs : Γ ⊢[PRAAx] le R (unit (two*u)))
    (tailPay : Γ ⊢[PRAAx] le ((num 4*TwistThetaOrdinaryDirichletCofinal.cost d R)*D) (unit u))
    (rowPay : Γ ⊢[PRAAx] le ((N*num 18)*D) (unit r))
    (wide : Γ ⊢[PRAAx] RetainedWideEvaluatorAgreement.source d (indexOfRaw d (legendreRaw d)) J a b tpos tneg den R) :
    let L := RetainedLocalEvaluatorAgreement.taylorData d (indexOfRaw d (legendreRaw d)) J a b tpos tneg den
    Γ ⊢[PRAAx] distanceBounded (powerPrefix N d r w B) (ap2 RetainedTaylorEvaluationName.nameF t L)
      (num 5) D := by
  intro L
  let s := observationClock d R D
  let o := indexOfRaw d (legendreRaw d)
  have raw := power_prefix_to_name N d r w B a b tpos tneg den R D u hp odd hB hD
    align lo hi hRs tailPay rowPay wide.andE₁
  have agree := RetainedWideEvaluatorAgreement.cross_agreement d o J a b tpos tneg den R wide
  have view := cross_at _ _ _ _ s t (cross_symm _ _ _ _ agree)
  have reserve : Γ ⊢[PRAAx] le one (comparisonCost d R+num 3) :=
    le_trans (by ipra_le! : Γ ⊢[PRAAx] le one (num 3 : PTm n)) (le_add_left _ _)
  have hs := le_trans (le_congr (one_mul D) (.eqRefl _) (mul_le_mul_right D reserve))
    (binary_length_correct (Γ := Γ) ((comparisonCost d R+num 3)*D)).andE₁
  have last := GaussianRationalDistanceOrder.distance_two_errors _ _ _ _ _ (unit_positive s)
    (unit_positive t) hD hs ht view
  exact distance_congr (.eqRefl _) (.eqRefl _) (by ipra_ring) (.eqRefl _)
    (distance_triangle_same _ _ _ _ _ _ hD raw last)

#print axioms power_prefix_to_name
#print axioms power_prefix_to_taylor

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TwistThetaOrdinaryDirichletTarget
