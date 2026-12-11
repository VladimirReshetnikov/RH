import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TwistThetaCommonMellinPolynomialSlices
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TwistThetaLeftMellinDetectorPolynomial

/-! On the left edge the actual unmarked ordinary detector controls the
compact slices of the same origin polynomials used on the right edge. -/

set_option autoImplicit false

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TwistThetaCommonMellinDetectorSlice

open_ipra
open LeanProofs.IPRA.Analysis
open GaussianEulerIntegrandName (coefficient)
open GaussianRationalHorner (evaluate)
open GaussianRationalMetric (bounded)
open GaussianRationalReciprocal (bound_congr)
open TwistChoiceSelection (parameters)
open TwistThetaCommonMellinPolynomialSlices (originPolynomialSlice compact_slice_evaluation)
open TwistThetaDetectorGrid (meshFactor mesh_factor_positive panelCount)
open TwistThetaLeftMellinDetector (detectorNumerator)
open TwistThetaLeftMellinDetectorPolynomial (taylorPrecision ordinary_unmarked_polynomial_bounds)
open TwistThetaLeftMellinPolynomialGrid (logCap)
open TwistThetaLeftMellinPowerNorm (halfReal)
open TwistThetaMellinAffinePower (centered)
open TwistThetaOrdinaryAmplitudes (plainBody mobiusBody)
open TwistThetaPrimitiveCatalogueWidth (selector selectorData)
open TwistThetaTruncationGrid (coefficientCutoff)
open TwistThetaWidthRefinedScores (widthPrecision)

variable {n : ℕ} {Γ : List (Fm PTm n)}

theorem ordinary_detector_slice_bounds (i q a k W s p₀ p z L R r w B M E : PTm n)
    (hq : Γ ⊢[PRAAx] le one q) (hW : Γ ⊢[PRAAx] le one W)
    (large : Γ ⊢[PRAAx] le (num 48) (pw (q*W) k))
    (hR : Γ ⊢[PRAAx] le one R) (hB : Γ ⊢[PRAAx] le one B) (half : Γ ⊢[PRAAx] halfReal w B)
    (clock₀ : Γ ⊢[PRAAx] le (widthPrecision q k W) p₀) (clock : Γ ⊢[PRAAx] le (widthPrecision q k W) p)
    (off : Γ ⊢[PRAAx] inst2 selector (succ i) (parameters q a (selectorData q k W s p₀ z)) ≐ zero)
    (disk : Γ ⊢[PRAAx] bounded (coefficient w B) M one) :
    let T := pw (q*W) k
    let N := coefficientCutoff T
    let K := meshFactor T N
    (Γ ⊢[PRAAx] le (logCap K T R) E) → (Γ ⊢[PRAAx] le (taylorPrecision T) r) →
    let V := (T*K)*R
    let start := pred (K*R)
    let count := R*panelCount K T
    let A := detectorNumerator q W
    let u := centered w B
    let F := evaluate (originPolynomialSlice plainBody start count (N+L) i V one p zero z M E r) u
    let G := evaluate (originPolynomialSlice mobiusBody start count (N+L) i V one p zero z M E r) u
    (Γ ⊢[PRAAx] bounded F (two*A+one) (num 128) ⋏ bounded G (two*A+one) (num 128)) := by
  intro T N K logs late V start count A u F G
  have hT : Γ ⊢[PRAAx] le one T := le_trans (by ipra_le!) large
  have hK := mesh_factor_positive T N hT
  have moments := ordinary_unmarked_polynomial_bounds i q a k W s p₀ p z L R r w B M E
    hq hW large hR hB half clock₀ clock off disk logs late
  have first := compact_slice_evaluation plainBody (N+L) i K T R one p zero z M E r u hK hR
  have second := compact_slice_evaluation mobiusBody (N+L) i K T R one p zero z M E r u hK hR
  exact .andI (bound_congr first.eqSymm (.eqRefl _) (.eqRefl _) moments.andE₁)
    (bound_congr second.eqSymm (.eqRefl _) (.eqRefl _) moments.andE₂)

#print axioms ordinary_detector_slice_bounds

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TwistThetaCommonMellinDetectorSlice
