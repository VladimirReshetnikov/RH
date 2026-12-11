import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TwistThetaOrdinaryDirichletTarget
import IPRADerivations.AnalyticNumberTheory.GRH.Contours.Kernel.RetainedFullReportEvaluatorAgreement
import IPRADerivations.AnalyticNumberTheory.GRH.Evaluators.CharacterSamples.RawCharacterStridedAgreement

/-! Preserve the literal earlier Taylor observation while refining the
raw Dirichlet tail at an independently computed precision. -/

set_option autoImplicit false
set_option maxHeartbeats 750000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TwistThetaOrdinaryDirichletClockTransfer

open_ipra
open LeanProofs.IPRA.Analysis
open GaussianCoefficientNameBounds (unit unit_positive)
open GaussianEulerIntegrandName (coefficient)
open GaussianGammaEulerHeadShift (shifted)
open GaussianNameEquivalence (crossEquivalent cross_at cross_symm cross_trans)
open GaussianRationalDistanceOrder (distance_radius_mono)
open GaussianRationalHorner (positive_product)
open GaussianRationalMetric (distanceBounded)
open GaussianRootSchedule (binary_length_correct)
open GeneratedExponentTables (indexOfRaw)
open PrimeRemainderLegendrePacket (legendreRaw)
open RetainedLocalEvaluatorAgreement (centeredQuery taylorData rawData taylor_source_of_wide)
open RawCharacterPrunedSampling (comparisonCost)
open RawCharacterWeightedPhaseAgreement (coordinate)
open TwistThetaOrdinaryDirichletPrefix (powerPrefix)
open TwistThetaOrdinaryDirichletTarget (observationClock power_prefix_to_name)

variable {n : ℕ} {Γ : List (Fm PTm n)}

/-- The original Taylor and growing-weight names refer to the same
character query, with the original admissibility guards. -/
def characterInputs (d o J a b tpos tneg den R : PTm n) : Fm PTm n :=
  RawCharacterCauchyName.source d o a b tpos tneg den R ⋏
    RetainedTaylorEvaluationName.source d o J (centeredQuery J a b tpos tneg den) ⋏
    crossEquivalent RetainedTaylorEvaluationName.nameF RawCharacterGrowingWeightName.nameF
      (taylorData d o J a b tpos tneg den) (rawData d o a b tpos tneg den R)

def evaluatorInputs (d J a b tpos tneg den R : PTm n) : Fm PTm n :=
  characterInputs d (indexOfRaw d (legendreRaw d)) J a b tpos tneg den R

theorem evaluator_inputs_of_wide (d J a b tpos tneg den R : PTm n)
    (wide : Γ ⊢[PRAAx] RetainedWideEvaluatorAgreement.source d (indexOfRaw d (legendreRaw d)) J a b tpos tneg den R) :
    Γ ⊢[PRAAx] evaluatorInputs d J a b tpos tneg den R := by
  let o := indexOfRaw d (legendreRaw d)
  exact .andI wide.andE₁ (.andI (taylor_source_of_wide d o J a b tpos tneg den R wide)
    (RetainedWideEvaluatorAgreement.cross_agreement d o J a b tpos tneg den R wide))

/-- At real part at least one half, the full report comparison through
the stride-16 sampler also identifies the original growing-weight name. -/
theorem character_inputs_of_report (d o J a b tpos tneg den R : PTm n)
    (right : Γ ⊢[PRAAx] le b (two*a))
    (report : Γ ⊢[PRAAx] RetainedFullReportEvaluatorAgreement.source d o J a b tpos tneg den R) :
    Γ ⊢[PRAAx] characterInputs d o J a b tpos tneg den R := by
  have h := report.andE₁
  have raw : Γ ⊢[PRAAx] RawCharacterCauchyName.source d o a b tpos tneg den R :=
    .andI h.andE₁ (.andI h.andE₂.andE₁ (.andI h.andE₂.andE₂.andE₁ (.andI right
      (.andI h.andE₂.andE₂.andE₂.andE₂.andE₁ h.andE₂.andE₂.andE₂.andE₂.andE₂.andE₁))))
  have agree := RetainedFullReportEvaluatorAgreement.cross_agreement d o J a b tpos tneg den R report
  have stride := RawCharacterStridedAgreement.cross_agreement d o a b tpos tneg den R (num 16) raw (by ipra_pos)
  exact .andI raw (.andI (RetainedFullReportEvaluatorAgreement.taylor_source d o J a b tpos tneg den R report)
    (cross_trans _ _ _ _ _ _ agree (cross_symm _ _ _ _ stride)))

theorem evaluator_inputs_of_report (d J a b tpos tneg den R : PTm n)
    (right : Γ ⊢[PRAAx] le b (two*a))
    (report : Γ ⊢[PRAAx] RetainedFullReportEvaluatorAgreement.source d (indexOfRaw d (legendreRaw d)) J a b tpos tneg den R) :
    Γ ⊢[PRAAx] evaluatorInputs d J a b tpos tneg den R :=
  character_inputs_of_report d _ J a b tpos tneg den R right report

theorem combine_clocks (x y z D Q U V : PTm n)
    (hD : Γ ⊢[PRAAx] le one D) (hQ : Γ ⊢[PRAAx] le one Q)
    (hU : Γ ⊢[PRAAx] le one U) (hV : Γ ⊢[PRAAx] le one V)
    (hDU : Γ ⊢[PRAAx] le D U) (hFine : Γ ⊢[PRAAx] le (num 16*Q) D)
    (hTaylor : Γ ⊢[PRAAx] le (num 4*Q) (num 3*V))
    (first : Γ ⊢[PRAAx] distanceBounded x y (num 3) D)
    (last : Γ ⊢[PRAAx] distanceBounded y z (U+V) (U*V)) :
    Γ ⊢[PRAAx] distanceBounded x z one Q := by
  let M := D*(U*V)
  have hUV := positive_product U V hU hV
  have hM := positive_product D (U*V) hD hUV
  have path := GaussianReconstructionRoots.distance_triangle _ _ _ _ _ _ _ hD hUV first last
  have normalize : Γ ⊢[PRAAx] le ((num 3*(U*V)+(U+V)*D)*Q) ((num 4*V+D)*(U*Q)) := by
    have h := mul_le_mul_right (V*Q) hDU
    ipra_le sl h using ring
  have fit : Γ ⊢[PRAAx] le ((num 4*V+D)*(U*Q)) M := by
    apply Common.mul_cancel_le (show Γ ⊢[PRAAx] le one (num 4 : PTm n) by ipra_le!)
    have first := mul_le_mul_right (U*V) hFine
    have last := mul_le_mul_right (D*U) hTaylor
    exact le_congr (by ipra_ring) (by dsimp only [M]; ipra_ring) (add_le_add₂ first last)
  exact distance_radius_mono _ _ _ _ one Q hM hQ
    (le_congr (.eqRefl _) (one_mul M).eqSymm (le_trans normalize fit)) path

/-- The computed Taylor stage need only pay its own term in the
distance, even though the literal raw cutoff uses a later clock. -/
theorem power_prefix_at_earlier_taylor_of_inputs
    (N d J t r w B a b tpos tneg den R D Q u : PTm n)
    (hp : Γ ⊢[PRAAx] Primes.prime d) (odd : Γ ⊢[PRAAx] par d ≐ one)
    (hB : Γ ⊢[PRAAx] le one B) (hD : Γ ⊢[PRAAx] le one D) (hQ : Γ ⊢[PRAAx] le one Q)
    (hFine : Γ ⊢[PRAAx] le (num 16*Q) D) (hTaylor : Γ ⊢[PRAAx] le (num 4*Q) (num 3*unit t))
    (align : Γ ⊢[PRAAx] coefficient (shifted (shifted w B) B) B ≐ coordinate a b tpos tneg den)
    (lo : Γ ⊢[PRAAx] le (unit (two*u)) N) (hi : Γ ⊢[PRAAx] le N (unit (two*succ u)))
    (hRs : Γ ⊢[PRAAx] le R (unit (two*u)))
    (tailPay : Γ ⊢[PRAAx] le ((num 4*TwistThetaOrdinaryDirichletCofinal.cost d R)*D) (unit u))
    (rowPay : Γ ⊢[PRAAx] le ((N*num 18)*D) (unit r))
    (inputs : Γ ⊢[PRAAx] evaluatorInputs d J a b tpos tneg den R) :
    let L := RetainedLocalEvaluatorAgreement.taylorData d (indexOfRaw d (legendreRaw d)) J a b tpos tneg den
    Γ ⊢[PRAAx] distanceBounded (powerPrefix N d r w B) (ap2 RetainedTaylorEvaluationName.nameF t L) one Q := by
  intro L
  let s := observationClock d R D
  have raw := power_prefix_to_name N d r w B a b tpos tneg den R D u hp odd hB hD
    align lo hi hRs tailPay rowPay inputs.andE₁
  have view := cross_at _ _ _ _ s t (cross_symm _ _ _ _ inputs.andE₂.andE₂)
  have reserve : Γ ⊢[PRAAx] le one (comparisonCost d R+num 3) :=
    le_trans (by ipra_le! : Γ ⊢[PRAAx] le one (num 3 : PTm n)) (le_add_left _ _)
  have hs := le_trans (le_congr (one_mul D) (.eqRefl _) (mul_le_mul_right D reserve))
    (binary_length_correct (Γ := Γ) ((comparisonCost d R+num 3)*D)).andE₁
  exact combine_clocks _ _ _ D Q (unit s) (unit t) hD hQ (unit_positive s) (unit_positive t)
    hs hFine hTaylor raw view

/-- Specialization to the wide-disk evaluator agreement. -/
theorem power_prefix_at_earlier_taylor
    (N d J t r w B a b tpos tneg den R D Q u : PTm n)
    (hp : Γ ⊢[PRAAx] Primes.prime d) (odd : Γ ⊢[PRAAx] par d ≐ one)
    (hB : Γ ⊢[PRAAx] le one B) (hD : Γ ⊢[PRAAx] le one D) (hQ : Γ ⊢[PRAAx] le one Q)
    (hFine : Γ ⊢[PRAAx] le (num 16*Q) D) (hTaylor : Γ ⊢[PRAAx] le (num 4*Q) (num 3*unit t))
    (align : Γ ⊢[PRAAx] coefficient (shifted (shifted w B) B) B ≐ coordinate a b tpos tneg den)
    (lo : Γ ⊢[PRAAx] le (unit (two*u)) N) (hi : Γ ⊢[PRAAx] le N (unit (two*succ u)))
    (hRs : Γ ⊢[PRAAx] le R (unit (two*u)))
    (tailPay : Γ ⊢[PRAAx] le ((num 4*TwistThetaOrdinaryDirichletCofinal.cost d R)*D) (unit u))
    (rowPay : Γ ⊢[PRAAx] le ((N*num 18)*D) (unit r))
    (wide : Γ ⊢[PRAAx] RetainedWideEvaluatorAgreement.source d (indexOfRaw d (legendreRaw d)) J a b tpos tneg den R) :
    let L := RetainedLocalEvaluatorAgreement.taylorData d (indexOfRaw d (legendreRaw d)) J a b tpos tneg den
    Γ ⊢[PRAAx] distanceBounded (powerPrefix N d r w B) (ap2 RetainedTaylorEvaluationName.nameF t L) one Q :=
  power_prefix_at_earlier_taylor_of_inputs N d J t r w B a b tpos tneg den R D Q u
    hp odd hB hD hQ hFine hTaylor align lo hi hRs tailPay rowPay
    (evaluator_inputs_of_wide d J a b tpos tneg den R wide)

#print axioms character_inputs_of_report
#print axioms combine_clocks
#print axioms power_prefix_at_earlier_taylor
#print axioms evaluator_inputs_of_report

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TwistThetaOrdinaryDirichletClockTransfer
