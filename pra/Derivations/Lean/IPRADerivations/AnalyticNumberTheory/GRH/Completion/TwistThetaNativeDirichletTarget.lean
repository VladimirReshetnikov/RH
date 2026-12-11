import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TwistThetaNativePowerPrefix
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TwistThetaOrdinaryDirichletClockTransfer

/-! Identify the native Dirichlet prefix with the stored Taylor name.
Refine the coefficient samples at the long cutoff first. The interval
bound then permits a return to the earlier polynomial and its clocks. -/

set_option autoImplicit false
set_option maxHeartbeats 1150000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TwistThetaNativeDirichletTarget

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.MasterCertificate (entry)
open CharacterRootPhaseCutoffs (phasePrecisionFloor)
open GaussianCoefficientNameBounds (unit unit_positive)
open GaussianGammaEulerHeadShift (shifted)
open GaussianNameEquivalence (cross_at cross_symm)
open GaussianRationalDistanceOrder (distance_congr distance_radius_mono distance_symmetric distance_triangle_same)
open GaussianRationalMetric (distanceBounded)
open GaussianRootSchedule (binaryLength binary_length_correct)
open GeneratedExponentTables (count)
open PrimeRemainderLegendreSampleReadback (twistPhaseClock)
open PrimeRemainderTwistOrdinal (table)
open RawCharacterPrunedSampling (inputPrecision comparisonCost shortCutoff name_against_prefix)
open RawCharacterRealWeightAgreement (rawClock)
open RawCharacterWeightedPhaseAgreement (coordinate)
open RetainedCharacterDyadicRadius (phaseClock)
open TwistThetaCharacterAmplitudes (characterData rawCharacterBody)
open TwistThetaNativeDirichletCofinal (cost cutoff_distance)
open TwistThetaNativePowerPrefix (rowCost)
open TwistThetaNativeTablePrefix (budget)
open TwistThetaOrdinaryDirichletClockTransfer (characterInputs combine_clocks)
open TwistThetaOrdinaryDirichletTarget (quarterIndex quarter_band)
open TwistThetaRightDirichletPrefix (dirichletPrefix)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def observation (M R D : PTm n) := binaryLength ((comparisonCost M R+one)*D)

/-- Pay the table readback on the entire longer prefix with one unit
of precision at the raw observation. -/
theorem table_payment (H s : PTm n) :
    Γ ⊢[PRAAx] le (H*budget*unit s) (one*unit (inputPrecision s H+binaryLength budget)) := by
  have paid := Common.mul_le_mul (mul_le_mul_left (unit s) (binary_length_correct (Γ := Γ) H).andE₁)
    (binary_length_correct (Γ := Γ) (budget : PTm n)).andE₁
  have split := (pw_add (Γ := Γ) two (inputPrecision s H) (binaryLength budget)).eqTrans
    (congrMul (pw_add two s (binaryLength H)) (.eqRefl _))
  exact le_congr (by ipra_ring) (split.eqSymm.eqTrans (one_mul _).eqSymm) paid

theorem prefix_to_name (N q o d c₀ s₀ r w B a b tpos tneg den R D u : PTm n)
    (hq : Γ ⊢[PRAAx] le one q) (ho : Γ ⊢[PRAAx] lt o (count q))
    (hd : Γ ⊢[PRAAx] Primes.prime d) (odd : Γ ⊢[PRAAx] par d ≐ one)
    (cop : Γ ⊢[PRAAx] gcd q d ≐ one) (phase : Γ ⊢[PRAAx] le (phaseClock r) c₀)
    (hB : Γ ⊢[PRAAx] le one B) (hD : Γ ⊢[PRAAx] le one D)
    (align : Γ ⊢[PRAAx] GaussianEulerIntegrandName.coefficient (shifted (shifted w B) B) B ≐
      coordinate a b tpos tneg den)
    (lo : Γ ⊢[PRAAx] le (unit (two*u)) N) (hi : Γ ⊢[PRAAx] le N (unit (two*succ u)))
    (hRs : Γ ⊢[PRAAx] le R (unit (two*u)))
    (tailPay : Γ ⊢[PRAAx] le ((num 4*cost q d R)*D) (unit u))
    (rowPay : Γ ⊢[PRAAx] le ((N*rowCost)*D) (unit r))
    (raw : Γ ⊢[PRAAx] RawCharacterCauchyName.source (q*d) (entry (table q d) o) a b tpos tneg den R) :
    let s := observation (q*d) R D
    Γ ⊢[PRAAx] distanceBounded (dirichletPrefix rawCharacterBody N d (characterData q o c₀ s₀) r w B)
      (ap2 RawCharacterGrowingWeightName.nameF s
        (RawCharacterGrowingWeightName.data (q*d) (entry (table q d) o) a b tpos tneg den R))
      (num 3) D := by
  intro s
  let M := q*d
  let j := entry (table q d) o
  let t := u+s
  let v := t+quarterIndex M
  let H := shortCutoff M t
  let P := inputPrecision s H
  let p := r+two*v+P
  let K := rawClock p b+P
  let E := P+binaryLength budget
  let c := c₀+twistPhaseClock d E+phasePrecisionFloor P
  unfold RawCharacterCauchyName.source at raw
  ipra_rcases raw as ⟨hM, _, hb, hab, hden, hR⟩
  have hst : Γ ⊢[PRAAx] le s t := le_add_left s u
  have huv : Γ ⊢[PRAAx] le u v := le_trans (le_add_right u s) (le_add_right _ _)
  have hvp : Γ ⊢[PRAAx] le (two*v) p := le_trans (le_add_left _ r) (le_add_right _ _)
  have hpr : Γ ⊢[PRAAx] le r p := le_trans (le_add_right r _) (le_add_right _ _)
  have later : Γ ⊢[PRAAx] le c₀ c := le_trans (le_add_right _ _) (le_add_right _ _)
  have late : Γ ⊢[PRAAx] le (phaseClock zero) c := by
    exact le_trans (le_trans (by ipra_le! using [phaseClock, phasePrecisionFloor]) phase) later
  have band := quarter_band M hM
  have loH : Γ ⊢[PRAAx] le (unit (two*v)) H :=
    le_congr ((congrAp2 powF (by dsimp only [v]; ipra_ring) (.eqRefl two)).eqTrans
      (pw_add two (two*quarterIndex M) (two*t))).eqSymm (.eqRefl _)
      (mul_le_mul_right (unit (two*t)) band.andE₁)
  have hiH : Γ ⊢[PRAAx] le H (unit (two*succ v)) :=
    le_congr (.eqRefl _) ((congrAp2 powF (by dsimp only [v]; ipra_ring) (.eqRefl two)).eqTrans
      (pw_add two (two*succ (quarterIndex M)) (two*t))).eqSymm
      (mul_le_mul_right (unit (two*t)) band.andE₂)
  have hRH := le_trans hRs (le_trans (GaussianExponentialReference.unit_monotone (mul_le_mul_left two huv)) loH)
  have rawRows := TwistThetaNativeTablePrefix.prefix_distance H q o d c K p a b tpos tneg den E
    hq ho hd odd cop hden (le_trans (le_add_left _ _) (le_add_right _ _))
  have hs := unit_positive (Γ := Γ) s
  have read := name_against_prefix s t M j c K p a b tpos tneg den R raw hst hRH
    (le_add_left _ _) (le_add_left _ _) (le_add_left _ _)
  have names := distance_triangle_same _ _ _ _ _ _ hs read
    (distance_radius_mono _ _ _ _ _ _ (unit_positive E) hs (table_payment H s) rawRows)
  have namePay : Γ ⊢[PRAAx] le ((comparisonCost M R+one)*D) (unit s) := (binary_length_correct _).andE₁
  have first := distance_radius_mono _ _ _ _ one D hs hD
    (le_congr (.eqRefl _) (one_mul _).eqSymm namePay) names
  have tail := cutoff_distance q o d c N H K p a b tpos tneg den R u v hq ho hd odd cop late
    hb hab hden hR hRs lo hi loH hiH huv hvp
  have middle := distance_radius_mono _ _ _ _ one D (unit_positive u) hD
    (le_congr (.eqRefl _) (one_mul _).eqSymm tailPay) tail
  have power := TwistThetaNativePowerPrefix.prefix_distance N q o d c c₀ s₀ K p r w B a b tpos tneg den
    hq ho phase later hB hb hden (le_add_right _ _) hpr align
  have last := distance_radius_mono _ _ _ _ one D (unit_positive r) hD
    (le_congr (.eqRefl _) (one_mul _).eqSymm rowPay) power
  have joined := distance_triangle_same _ _ _ _ _ _ hD
    (distance_triangle_same _ _ _ _ _ _ hD first middle) last
  exact distance_congr (.eqRefl _) (.eqRefl _) (by ipra_ring) (.eqRefl _)
    (distance_symmetric _ _ _ _ hD joined)

theorem prefix_to_taylor (N q o d c₀ s₀ J t r w B a b tpos tneg den R D Q u : PTm n)
    (hq : Γ ⊢[PRAAx] le one q) (ho : Γ ⊢[PRAAx] lt o (count q))
    (hd : Γ ⊢[PRAAx] Primes.prime d) (odd : Γ ⊢[PRAAx] par d ≐ one)
    (cop : Γ ⊢[PRAAx] gcd q d ≐ one) (phase : Γ ⊢[PRAAx] le (phaseClock r) c₀)
    (hB : Γ ⊢[PRAAx] le one B) (hD : Γ ⊢[PRAAx] le one D)
    (hQ : Γ ⊢[PRAAx] le one Q) (fine : Γ ⊢[PRAAx] le (num 16*Q) D)
    (late : Γ ⊢[PRAAx] le (num 4*Q) (num 3*unit t))
    (align : Γ ⊢[PRAAx] GaussianEulerIntegrandName.coefficient (shifted (shifted w B) B) B ≐
      coordinate a b tpos tneg den)
    (lo : Γ ⊢[PRAAx] le (unit (two*u)) N) (hi : Γ ⊢[PRAAx] le N (unit (two*succ u)))
    (hRs : Γ ⊢[PRAAx] le R (unit (two*u)))
    (tailPay : Γ ⊢[PRAAx] le ((num 4*cost q d R)*D) (unit u))
    (rowPay : Γ ⊢[PRAAx] le ((N*rowCost)*D) (unit r))
    (inputs : Γ ⊢[PRAAx] characterInputs (q*d) (entry (table q d) o) J a b tpos tneg den R) :
    let L := RetainedLocalEvaluatorAgreement.taylorData (q*d) (entry (table q d) o) J a b tpos tneg den
    Γ ⊢[PRAAx] distanceBounded (dirichletPrefix rawCharacterBody N d (characterData q o c₀ s₀) r w B)
      (ap2 RetainedTaylorEvaluationName.nameF t L) one Q := by
  intro L
  let s := observation (q*d) R D
  have raw := prefix_to_name N q o d c₀ s₀ r w B a b tpos tneg den R D u hq ho hd odd cop phase
    hB hD align lo hi hRs tailPay rowPay inputs.andE₁
  have view := cross_at _ _ _ _ s t (cross_symm _ _ _ _ inputs.andE₂.andE₂)
  have paid : Γ ⊢[PRAAx] le D (unit s) := le_trans
    (le_congr (one_mul D) (.eqRefl _) (mul_le_mul_right D (le_add_left one (comparisonCost (q*d) R))))
    (binary_length_correct _).andE₁
  exact combine_clocks _ _ _ D Q (unit s) (unit t) hD hQ (unit_positive s) (unit_positive t)
    paid fine late raw view

#print axioms prefix_to_taylor
#print axioms table_payment
#print axioms prefix_to_name

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TwistThetaNativeDirichletTarget
