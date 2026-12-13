import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalVacuumJacobiSigmaDerivativeHead
import IPRADerivations.Analysis.Polynomials.Taylor.GaussianRational.GaussianRationalFirstOrderPolynomial

/-! A positive lower bound for the original finite derivative at the
half-period. The relative tail is paid before multiplying by the
leading Gaussian, so the phase clock is independent of its small
radial magnitude. -/

set_option autoImplicit false
set_option maxHeartbeats 160000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalVacuumJacobiSigmaDerivativeApart

open_ipra
open LeanProofs.IPRA.Analysis
open GaussianBoundedInverseApartness (lower_under_half_error)
open GaussianCoefficientNameBounds (unit unit_positive)
open GaussianEulerDecayMesh (observation)
open GaussianExponentialReference (unit_monotone)
open GaussianRationalCoefficientScaling (qmul_add)
open GaussianRationalDistanceOrder (distance_congr)
open GaussianRationalFiniteSum (sum_shift_first)
open GaussianRationalFirstOrderPolynomial (increment_distance)
open GaussianRationalHorner (qadd qmul positive_product)
open GaussianRationalLowerBounds (lower lower_congr product_lower)
open GaussianRationalMetric (distanceBounded)
open GaussianRationalPowerDifference (distance_refl_zero)
open GaussianReconstructionRoots (distance_triangle)
open GaussianRootSchedule (binaryLength binary_length_correct)
open QSumTactics (qsum_distance_add_same)
open TerminalVacuumJacobiCoefficient (numerator denominator coefficient_range)
open TerminalVacuumJacobiDerivativeRows (derivativeWindow derivativeBody)
open TerminalVacuumJacobiOrigin (time timeDenominator)
open TerminalVacuumJacobiOriginFloor (decay_floor phaseClock)
open TerminalVacuumJacobiOriginSchedule (denominator_positive)
open TerminalVacuumJacobiSigmaDerivativeFactor (commonFactor rowError)
open TerminalVacuumJacobiSigmaDerivativeHead (normalizedHead idealHead read_head ideal_floor separationClock)
open TerminalVacuumJacobiSigmaDerivativeTail (actualData actualTail relativeTail relative_bound)
open TerminalVacuumJacobiSigmaPhaseFloor (pi_floor)

variable {n : ℕ} {Γ : List (Fm PTm n)}
local notation "Z0" => ZT.ofNat zero
local notation "Z1" => ZT.ofNat one
local notation "𝔞" t:max => Groth.ι (Q.mk _ t)

def model (p q c e K : PTm n) := qadd (normalizedHead p) (relativeTail p q c e K)
def errorCost (K : PTm n) := K*(two*rowError K)
def radialDenominator (T : PTm n) := pw (num 3) T
def phaseFloor (n : ℕ) : PTm n := num 552+(phaseClock n+separationClock n)
def valueFloor (T K : PTm n) : PTm n :=
  binaryLength (num 8*radialDenominator T+(num 64*radialDenominator T)*errorCost K)

theorem model_floor (p q c e K : PTm n)
    (he : Γ ⊢[PRAAx] le one e) (hc : Γ ⊢[PRAAx] le (two*e) c)
    (hp : Γ ⊢[PRAAx] le (num 552) p) (headFloor : Γ ⊢[PRAAx] le (phaseClock n) p)
    (headCompare : Γ ⊢[PRAAx] le (separationClock n) p) :
    Γ ⊢[PRAAx] lower (model p q c e K) (num 3) (two*two) := by
  have h35 : Γ ⊢[PRAAx] le one (num 35 : PTm n) := by ipra_le!
  have h8 : Γ ⊢[PRAAx] le one (num 8 : PTm n) := by ipra_le!
  have withTail := increment_distance (normalizedHead p) (relativeTail p q c e K) _ _ h35
    (relative_bound p q c e K he hc hp)
  have close := distance_triangle _ _ _ _ _ _ _ h35 h8 withTail
    (TerminalVacuumJacobiSigmaDerivativeHead.comparison p headCompare)
  exact lower_under_half_error _ _ _ _ _ _ Common.one_le_two (positive_product _ _ h35 h8)
    (ideal_floor p headFloor) close (by ipra_le!)

/-- The literal finite derivative is within its paid row error of
the product of the common leading factor and the normalized model. -/
theorem whole_comparison (p q c e H h K : PTm n)
    (he : Γ ⊢[PRAAx] le one e) (hc : Γ ⊢[PRAAx] le (two*e) c) (hp : Γ ⊢[PRAAx] le (num 552) p) :
    Γ ⊢[PRAAx] distanceBounded (derivativeWindow p q two c e H h (succ K) Z1 Z0)
      (qmul (commonFactor q c e H h) (model p q c e K)) (errorCost K) (unit q) := by
  let C := commonFactor q c e H h
  let U := unit q
  let head := inst2 derivativeBody zero (actualData p q c e H h)
  have hU := unit_positive (Γ := Γ) q
  have read := sum_shift_first (Γ := Γ) derivativeBody K (actualData p q c e H h)
  have first := distance_congr (.eqRefl head) (read_head p q c e H h he) (.eqRefl _) (.eqRefl _)
    (distance_refl_zero head U hU)
  have suffix := TerminalVacuumJacobiSigmaDerivativeTail.comparison p q c e H h K he hc hp
  exact distance_congr read.eqSymm (qmul_add C (normalizedHead p) (relativeTail p q c e K)).eqSymm
    (zero_add (errorCost K)) (.eqRefl _) (qsum_distance_add_same hU first suffix)

/-- Computed phase and value floors guarantee the original finite
derivative is bounded below, given any integral upper bound T on
the leading Gaussian exponent. The two precision clocks are free
above these floors. -/
theorem finite_apart (p q c e H h K T : PTm n)
    (he : Γ ⊢[PRAAx] le one e) (hc : Γ ⊢[PRAAx] le (two*e) c)
    (radius : Γ ⊢[PRAAx] le (c*(H*H)+time c zero) (T*timeDenominator e))
    (hp : Γ ⊢[PRAAx] le (phaseFloor n) p)
    (hq : Γ ⊢[PRAAx] le (valueFloor T K) q) :
    Γ ⊢[PRAAx] lower (derivativeWindow p q two c e H h (succ K) Z1 Z0)
      (num 42) (two*(num 32*radialDenominator T)) := by
  let B := radialDenominator T
  let W := errorCost K
  let C := commonFactor q c e H h
  have hB : Γ ⊢[PRAAx] le one B := GaussianFactorBudget.power_positive _ _ (by ipra_le!)
  have h8B : Γ ⊢[PRAAx] le one (num 8*B) := positive_product _ _ (by ipra_le!) hB
  have full : Γ ⊢[PRAAx] le (num 8*B+(num 64*B)*W) (unit q) :=
    le_trans (binary_length_correct (num 8*B+(num 64*B)*W)).andE₁ (unit_monotone hq)
  have pg := decay_floor q (c*(H*H)+time c zero) (timeDenominator e) T
    (denominator_positive e he) radius (le_trans (le_add_right _ _) full)
  have pc : Γ ⊢[PRAAx] lower C (num 7*two) ((num 8*B)*one) :=
    product_lower _ _ _ _ _ _ h8B (le_refl one) pg (pi_floor h)
  have ho : Γ ⊢[PRAAx] le (num 552) p := le_trans (le_add_right _ _) hp
  have hs : Γ ⊢[PRAAx] le (phaseClock n+separationClock n) p := le_trans (le_add_left _ _) hp
  have normalized := model_floor p q c e K he hc ho (le_trans (le_add_right _ _) hs) (le_trans (le_add_left _ _) hs)
  have modelFloor := product_lower _ _ _ _ _ _ (positive_product _ _ h8B (le_refl one))
    (positive_product _ _ Common.one_le_two Common.one_le_two) pc normalized
  have paid : Γ ⊢[PRAAx] le ((two*(num 32*B))*W) (num 42*unit q) := by
    have small : Γ ⊢[PRAAx] le ((num 64*B)*W) (unit q) := le_trans (le_add_left _ _) full
    ipra_le sl small+41*𝔞 (unit q)
  exact lower_under_half_error _ _ _ _ _ _ (positive_product _ _ (by ipra_le!) hB) (unit_positive q)
    (lower_congr (.eqRefl _) (by ipra_ring) (by ipra_ring) modelFloor)
    (whole_comparison p q c e H h K he hc ho) paid

/-- At a true coefficient snapshot the exponent bound is uniform
in the coefficient precision. -/
theorem snapshot_apart (p q d r H h K : PTm n) (hd : Γ ⊢[PRAAx] le (num 5) d)
    (hp : Γ ⊢[PRAAx] le (phaseFloor n) p)
    (hq : Γ ⊢[PRAAx] le (valueFloor ((H*H+one)*d) K) q) :
    Γ ⊢[PRAAx] lower (derivativeWindow p q two (numerator d r) (denominator r) H h (succ K) Z1 Z0)
      (num 42) (two*(num 32*radialDenominator ((H*H+one)*d))) := by
  let c := numerator d r
  let e := denominator r
  let T := (H*H+one)*d
  have guards := coefficient_range d r hd
  have radius : Γ ⊢[PRAAx] le (c*(H*H)+time c zero) (T*timeDenominator e) := by
    have upper : Γ ⊢[PRAAx] le c ((two*d)*e) := guards.andE₂.andE₂
    unfold T time timeDenominator TerminalVacuumJacobiOrigin.odd
    ipra_le (𝔞 H*𝔞 H+1)*sl upper+2*(𝔞 H*𝔞 H+1)*𝔞 d*𝔞 e
  exact finite_apart p q c e H h K T guards.andE₁ guards.andE₂.andE₁ radius hp hq

#print axioms model_floor
#print axioms whole_comparison
#print axioms finite_apart
#print axioms snapshot_apart

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalVacuumJacobiSigmaDerivativeApart
