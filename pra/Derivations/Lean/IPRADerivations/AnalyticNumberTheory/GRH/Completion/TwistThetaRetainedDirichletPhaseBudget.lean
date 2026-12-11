import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TwistThetaRetainedCompactSchedule

/-! The detector and native character observations independently pay
the same error for the full strip Dirichlet prefix. Neither observation
clock needs to be chosen after the other. -/

set_option autoImplicit false

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TwistThetaRetainedDirichletPhaseBudget

open_ipra
open LeanProofs.IPRA.Analysis
open GaussianCoefficientNameBounds (unit)
open GaussianExponentialReference (unit_monotone)
open GaussianRootSchedule (binary_length_correct)
open TwistThetaCoefficientPhaseTransfer (rowError)
open TwistThetaCommonChartMesh (rightMesh right_mesh_paid)
open TwistThetaCommonChartSchedule (columns)
open TwistThetaDetectorGrid (meshFactor mesh_factor_positive)
open TwistThetaNativeReciprocalSchedule (tailScale)
open TwistThetaOrdinaryPointwisePoisson (reserve)
open TwistThetaOrdinaryRightMeshSchedule (accuracyDenominator cutoffDemand)
open TwistThetaOrdinaryUniformRight (uniformSchedule lower_cutoff_paid)
open TwistThetaRetainedCompactSchedule (detectorBits)
open TwistThetaRightCommonInterval (fineStart)
open TwistThetaRightCutoffPayment (gridDemand)
open TwistThetaRightProductAssembly (productError)
open TwistThetaTruncationGrid (coefficientCutoff)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def demand (N P : PTm n) := N*(num 9*rowError)*P

private theorem columns_bound (t : PTm n) (large : Γ ⊢[PRAAx] le (num 128) t) :
    let M := num 16*(t*t)
    let A := num 3*M
    Γ ⊢[PRAAx] le (columns t (accuracyDenominator t)) (num 16*(A+(one+A))*(two*(M*M))) := by
  intro M A
  have ht : Γ ⊢[PRAAx] le one t := le_trans (by ipra_le!) large
  have square := le_congr (one_mul t) (.eqRefl _) (mul_le_mul_right t ht)
  have head : Γ ⊢[PRAAx] le (coefficientCutoff t) (num 16384*((t*t)*(t*t))) := by
    unfold coefficientCutoff
    ipra_le 16384*(𝔞 t)^2*sl square
  have length : Γ ⊢[PRAAx] le (tailScale (accuracyDenominator t)) (num 512*(t*t)) := by
    have raw : Γ ⊢[PRAAx] le (tailScale (accuracyDenominator t)) (num 65536*t) := by
      unfold tailScale accuracyDenominator productError
      ipra_le! with [ht]
    exact le_trans raw (le_congr (by ipra_ring) (by ipra_ring) (mul_le_mul_left (num 512*t) large))
  have floor : Γ ⊢[PRAAx] le (num 16384*((t*t)*(t*t))+(num 512*(t*t))*(num 512*(t*t))) (num 16*A*(two*(M*M))) := by
    unfold A M
    ipra_le! with [ht]
  exact le_trans (Common.add_le_add head (sq_le_sq length)) (le_trans floor
    (mul_le_mul_right _ (mul_le_mul_left _ (le_add_right _ _))))

theorem detector_paid (t s : PTm n) (large : Γ ⊢[PRAAx] le (num 128) t)
    (bits : Γ ⊢[PRAAx] le (detectorBits t) s) :
    Γ ⊢[PRAAx] le (demand (columns t (accuracyDenominator t)) (accuracyDenominator t)) (unit s) := by
  let M := num 16*(t*t)
  let C := two*(M*M)*rowError
  let A := num 3*M
  let E := two*reserve t (two*num 64)
  let P := accuracyDenominator t
  have ht : Γ ⊢[PRAAx] le one t := le_trans (by ipra_le!) large
  have accuracy : Γ ⊢[PRAAx] le (num 9*P) E := by
    unfold E reserve P accuracyDenominator productError
    ipra_le! with [ht]
  have upper : Γ ⊢[PRAAx] le (C+num 16*((A+(one+A))*C)*E) (unit s) :=
    le_trans (binary_length_correct _).andE₁ (unit_monotone bits)
  have combined := Common.mul_le_mul (mul_le_mul_right rowError (columns_bound t large)) accuracy
  exact le_trans (le_congr (by unfold P demand; ipra_ring) (by unfold C A M; ipra_ring) combined)
    (le_trans (le_add_left _ _) upper)

theorem native_paid (t z Y C : PTm n) (ht : Γ ⊢[PRAAx] le one t) :
    let J := uniformSchedule t z Y C
    Γ ⊢[PRAAx] le (demand J.columns (accuracyDenominator t)) (unit J.characterPrecision) := by
  intro J
  let V := J.timeDenominator
  let E := J.lowerTimeDenominator
  let N := J.columns
  let P := accuracyDenominator t
  let K := meshFactor t (coefficientCutoff t)
  let W := rightMesh t K J.meshDemand J.eulerPanels
  have hK := mesh_factor_positive t (coefficientCutoff t) ht
  have hEuler : Γ ⊢[PRAAx] le one J.eulerPanels := GaussianCompactRiemannName.mesh_positive _ _ _
  have hW := (right_mesh_paid t K J.meshDemand J.eulerPanels ht hK hEuler).andE₂
  have hFact := Common.one_le_of_pos (Primes.fact_pos (Γ := Γ) N)
  have start : Γ ⊢[PRAAx] le one (fineStart N W) := by ipra_pos with [hFact, hW] using [fineStart]
  have lower : Γ ⊢[PRAAx] le (num 4*gridDemand N P) V :=
    le_trans (lower_cutoff_paid t Y) (le_congr (Common.mul_one_right E) (.eqRefl _) (mul_le_mul_left E start))
  have first : Γ ⊢[PRAAx] le (demand N P) (two*V*rowError) := by
    unfold gridDemand at lower
    unfold demand
    ipra_le 2*𝔞 rowError*sl lower+7*𝔞 N*𝔞 rowError*𝔞 P
  exact le_trans (le_trans first (le_add_right _ (num 7))) (binary_length_correct _).andE₁

#print axioms detector_paid
#print axioms native_paid

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TwistThetaRetainedDirichletPhaseBudget
