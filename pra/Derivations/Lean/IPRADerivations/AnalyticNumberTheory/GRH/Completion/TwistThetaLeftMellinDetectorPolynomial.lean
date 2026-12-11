import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TwistThetaLeftMellinDetector
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TwistThetaLeftMellinPolynomialGrid

/-! The selected ordinary detector bounds the actual stored compact
polynomials at every original critical-line query in their common disk. -/

set_option autoImplicit false

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TwistThetaLeftMellinDetectorPolynomial

open_ipra
open LeanProofs.IPRA.Analysis
open GaussianCoefficientNameBounds (unit unit_positive bounded_radius_mono)
open GaussianEulerIntegrandName (coefficient)
open GaussianRationalDistanceOrder (distance_radius_mono distance_symmetric)
open GaussianRationalHorner (evaluate positive_product)
open GaussianRationalMetric (bounded distanceBounded)
open GaussianRootSchedule (binaryLength binary_length_correct)
open TwistChoiceSelection (parameters)
open TwistThetaDetectorGrid (meshFactor mesh_factor_positive)
open TwistThetaLeftMellinDetector (detectorNumerator ordinary_unmarked_grid_bounds)
open TwistThetaLeftMellinFineCells (thetaRadius)
open TwistThetaLeftMellinPolynomialGrid (gridPolynomial grid_polynomial_distance logCap)
open TwistThetaLeftMellinPowerNorm (halfReal)
open TwistThetaLeftMellinPrecision (rootPrecision root_precision_pays_power)
open TwistThetaMellinAffinePower (centered)
open TwistThetaOrdinaryAmplitudes (plainBody mobiusBody plain_unit_amplitudes mobius_unit_amplitudes)
open TwistThetaPrimitiveCatalogueWidth (selector selectorData)
open TwistThetaTruncationGrid (coefficientCutoff)
open TwistThetaWidthRefinedScores (widthPrecision)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def taylorPrecision (T : PTm n) : PTm n := binaryLength (num 80*thetaRadius T*num 128)
ipra_subst taylorPrecision [TwistThetaLeftMellinFineCells.subst_thetaRadius, GaussianRootSchedule.subst_binaryLength]

theorem taylor_precision_pays (T : PTm n) :
    Γ ⊢[PRAAx] le (num 80*thetaRadius T*num 128) (unit (taylorPrecision T)) :=
  (binary_length_correct _).andE₁

private theorem absorb_polynomial_error (g p E r A : PTm n)
    (near : Γ ⊢[PRAAx] distanceBounded g p E (unit r))
    (hG : Γ ⊢[PRAAx] bounded g A (num 64))
    (paid : Γ ⊢[PRAAx] le (E*num 128) (unit r)) :
    Γ ⊢[PRAAx] bounded p (two*A+one) (num 128) := by
  have hU := unit_positive (Γ := Γ) r
  have h64 : Γ ⊢[PRAAx] le one (num 64) := by ipra_pos
  have h128 : Γ ⊢[PRAAx] le one (num 128) := by ipra_pos
  have weak := distance_radius_mono _ _ _ _ one (num 128) hU h128
    (le_congr (.eqRefl _) (one_mul _).eqSymm paid) (distance_symmetric g p E (unit r) hU near)
  have estimate := GaussianReconstructionRoots.norm_from_distance p g one (num 128) A (num 64) h128 h64 weak hG
  exact bounded_radius_mono _ _ _ _ _ (positive_product _ _ h128 h64) h128
    (le_congr (.eqRefl _) (by ipra_ring) (le_refl ((one*num 64+A*num 128)*num 128))) estimate

/-- One actual unmarked principal row pays the two compact Taylor
polynomials, at the same candidate and any positive mesh refinement. -/
theorem ordinary_unmarked_polynomial_bounds (i q a k W s p₀ p z L R r w B M E : PTm n)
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
    let A := detectorNumerator q W
    let u := centered w B
    let F := evaluate (gridPolynomial plainBody (N+L) i K T R one p zero z M E r) u
    let G := evaluate (gridPolynomial mobiusBody (N+L) i K T R one p zero z M E r) u
    Γ ⊢[PRAAx] bounded F (two*A+one) (num 128) ⋏ bounded G (two*A+one) (num 128) := by
  intro T N K logs late A u F G
  let H := rootPrecision r
  have hT : Γ ⊢[PRAAx] le one T := le_trans (by ipra_le!) large
  have hN : Γ ⊢[PRAAx] le one (N+L) := by ipra_pos with [hT] using [N, coefficientCutoff]
  have hK := mesh_factor_positive T N hT
  have pay := le_trans (taylor_precision_pays T) (GaussianExponentialReference.unit_monotone late)
  have side := root_precision_pays_power T r hT
  have moments := ordinary_unmarked_grid_bounds i q a k W s p₀ p z L R r w B hq hW large hR hB half clock₀ clock off
  have first := grid_polynomial_distance plainBody (N+L) i K T R one p zero z H w B M E r hN hK hT hR
    (le_refl one) (plain_unit_amplitudes (N+L) zero) hB disk logs side
  have second := grid_polynomial_distance mobiusBody (N+L) i K T R one p zero z H w B M E r hN hK hT hR
    (le_refl one) (mobius_unit_amplitudes (N+L) zero) hB disk logs side
  exact .andI (absorb_polynomial_error _ _ _ _ _ first moments.andE₁ pay)
    (absorb_polynomial_error _ _ _ _ _ second moments.andE₂.andE₁ pay)

#print axioms taylor_precision_pays
#print axioms ordinary_unmarked_polynomial_bounds

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TwistThetaLeftMellinDetectorPolynomial
