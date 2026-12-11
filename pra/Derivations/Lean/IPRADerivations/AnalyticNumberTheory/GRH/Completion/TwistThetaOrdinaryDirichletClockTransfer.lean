import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TwistThetaOrdinaryDirichletTarget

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
open GaussianNameEquivalence (cross_at cross_symm)
open GaussianRationalDistanceOrder (distance_radius_mono)
open GaussianRationalHorner (positive_product)
open GaussianRationalMetric (distanceBounded)
open GaussianRootSchedule (binary_length_correct)
open GeneratedExponentTables (indexOfRaw)
open PrimeRemainderLegendrePacket (legendreRaw)
open RawCharacterPrunedSampling (comparisonCost)
open RawCharacterWeightedPhaseAgreement (coordinate)
open TwistThetaOrdinaryDirichletPrefix (powerPrefix)
open TwistThetaOrdinaryDirichletTarget (observationClock power_prefix_to_name)

variable {n : ℕ} {Γ : List (Fm PTm n)}

private theorem combine_clocks (x y z D Q U V : PTm n)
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
    Γ ⊢[PRAAx] distanceBounded (powerPrefix N d r w B) (ap2 RetainedTaylorEvaluationName.nameF t L) one Q := by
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
  exact combine_clocks _ _ _ D Q (unit s) (unit t) hD hQ (unit_positive s) (unit_positive t)
    hs hFine hTaylor raw view

#print axioms power_prefix_at_earlier_taylor

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TwistThetaOrdinaryDirichletClockTransfer
