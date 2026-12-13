import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalVacuumJacobiFejerUniqueness
import IPRADerivations.Core.AlgebraTactics

/-! An explicit Fourier uniqueness receiver for normalized section
values. A single coefficient comparison serves both the origin and
the desired residue, and fixes the scalar ambiguity in the spectrum. -/

set_option autoImplicit false

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalVacuumJacobiFejerPointCompare

open_ipra
open LeanProofs.IPRA.Analysis
open CharacterCyclicRootMultiplication (cyclicProductBudget)
open CharacterRootConjugateComplement (innerProductBudget)
open CharacterRootPhaseCutoffs (phasePrecisionFloor)
open GaussianCoefficientNameBounds (unit unit_positive)
open GaussianRationalCyclicShift (shiftedBody)
open GaussianRationalDistanceOrder (distance_radius_mono distance_symmetric distance_triangle_same)
open GaussianRationalHorner (qmul canonical)
open GaussianRationalMetric (bounded distanceBounded)
open GaussianRationalRoundedPower (distance_mul_left_one)
open GaussianRationalSyntheticDivision (qone)
open GaussianRootSchedule (binaryLength binary_length_correct)
open GaussianUniformFiniteSumBound (summandsBounded)
open TerminalVacuumJacobiFejerUniqueness (coefficientRows synthesis_close remove_scale)
open TwistThetaFejerApproximation (convolution)
open TwistThetaFejerShiftedSpectrum (convolution_shifted_synthesis)

variable {n : ℕ} {Γ : List (Fm PTm n)}
local notation "C" => pw (num 3) (num 8)

def sampled (f : PTm 2) (p P M a x : PTm n) :=
  convolution (shiftedBody f) p P M (GaussianRationalCyclicShift.data P a x)

def synthCharge (M B : PTm n) := M*(B*innerProductBudget+B*cyclicProductBudget)
def charge (M Bf Bg E U : PTm n) := synthCharge M Bf+M*(C*E)+U*synthCharge M Bg
def accuracy (M Bf Bg E U t : PTm n) := t+binaryLength (charge M Bf Bg E U)
def phaseClock (M Bf Bg E U t : PTm n) := phasePrecisionFloor (accuracy M Bf Bg E U t)
def pointCharge (F G U : PTm n) := F+one+U*G

private theorem convolution_comparison (f g : PTm 2) (p P M a x y c E Bf Bg U s : PTm n)
    (hP : Γ ⊢[PRAAx] le one P) (hM : Γ ⊢[PRAAx] le one M)
    (small : Γ ⊢[PRAAx] le M P) (ha : Γ ⊢[PRAAx] le a P)
    (hp : Γ ⊢[PRAAx] le (phasePrecisionFloor s) p)
    (scale : Γ ⊢[PRAAx] bounded c U one)
    (capsF : Γ ⊢[PRAAx] summandsBounded f P x Bf one) (capsG : Γ ⊢[PRAAx] summandsBounded g P y Bg one)
    (fourier : Γ ⊢[PRAAx] coefficientRows f g p P M x y c E (unit s)) :
    Γ ⊢[PRAAx] distanceBounded (sampled f p P M a x) (qmul c (sampled g p P M a y))
      (charge M Bf Bg E U) (unit s) := by
  have hS := unit_positive (Γ := Γ) s
  have first := convolution_shifted_synthesis f p P M a x s Bf hP hM small ha hp capsF
  have last := convolution_shifted_synthesis g p P M a y s Bg hP hM small ha hp capsG
  have mid := synthesis_close f g p P M a x y c E (unit s) hP hM hS fourier
  have lead := distance_triangle_same _ _ _ _ _ _ hS first mid
  exact distance_triangle_same _ _ _ _ _ _ hS lead
    (distance_mul_left_one hS scale (distance_symmetric _ _ _ _ hS last))

private theorem precision_paid (M Bf Bg E U t : PTm n) :
    Γ ⊢[PRAAx] le (charge M Bf Bg E U*unit t) (unit (accuracy M Bf Bg E U t)) := by
  let q := charge M Bf Bg E U
  let b := binaryLength q
  have paid := (binary_length_correct (Γ := Γ) q).andE₁
  exact le_congr (mul_comm (unit t) q) (pw_add two t b).eqSymm (mul_le_mul_left (unit t) paid)

/-- Certified root observations for one finite grid, with a single
coefficient tolerance, bound the scaled comparison of two actual
section samples at any address in that grid. -/
theorem scaled_point (f g : PTm 2) (p P M a x y c E Bf Bg U t F G u v : PTm n)
    (hP : Γ ⊢[PRAAx] le one P) (hM : Γ ⊢[PRAAx] le one M)
    (small : Γ ⊢[PRAAx] le M P) (ha : Γ ⊢[PRAAx] le a P)
    (hp : Γ ⊢[PRAAx] le (phaseClock M Bf Bg E U t) p)
    (scale : Γ ⊢[PRAAx] bounded c U one)
    (capsF : Γ ⊢[PRAAx] summandsBounded f P x Bf one) (capsG : Γ ⊢[PRAAx] summandsBounded g P y Bg one)
    (fourier : Γ ⊢[PRAAx] coefficientRows f g p P M x y c E (unit (accuracy M Bf Bg E U t)))
    (left : Γ ⊢[PRAAx] distanceBounded (sampled f p P M a x) u F (unit t))
    (right : Γ ⊢[PRAAx] distanceBounded (sampled g p P M a y) v G (unit t)) :
    Γ ⊢[PRAAx] distanceBounded u (qmul c v) (pointCharge F G U) (unit t) := by
  let s := accuracy M Bf Bg E U t
  have hT := unit_positive (Γ := Γ) t
  have raw := convolution_comparison f g p P M a x y c E Bf Bg U s hP hM small ha hp scale capsF capsG fourier
  have cost := precision_paid (Γ := Γ) M Bf Bg E U t
  have mid := distance_radius_mono _ _ _ _ one (unit t) (unit_positive s) hT
    (le_congr (.eqRefl _) (one_mul (unit s)).eqSymm cost) raw
  have lead := distance_triangle_same _ _ _ _ _ _ hT (distance_symmetric _ _ _ _ hT left) mid
  exact distance_triangle_same _ _ _ _ _ _ hT lead (distance_mul_left_one hT scale right)

/-- Comparing the two finite syntheses at zero removes their common
spectral scalar, using the same coefficient and precision certificates
at the requested residue. -/
theorem normalized_point (f g : PTm 2) (p P M a x y c E Bf Bg U t F G F₀ G₀ u v V : PTm n)
    (hP : Γ ⊢[PRAAx] le one P) (hM : Γ ⊢[PRAAx] le one M)
    (small : Γ ⊢[PRAAx] le M P) (ha : Γ ⊢[PRAAx] le a P)
    (hp : Γ ⊢[PRAAx] le (phaseClock M Bf Bg E U t) p)
    (hc : Γ ⊢[PRAAx] canonical c) (hv : Γ ⊢[PRAAx] canonical v)
    (scale : Γ ⊢[PRAAx] bounded c U one) (bound : Γ ⊢[PRAAx] bounded v V one)
    (capsF : Γ ⊢[PRAAx] summandsBounded f P x Bf one) (capsG : Γ ⊢[PRAAx] summandsBounded g P y Bg one)
    (fourier : Γ ⊢[PRAAx] coefficientRows f g p P M x y c E (unit (accuracy M Bf Bg E U t)))
    (originL : Γ ⊢[PRAAx] distanceBounded (sampled f p P M zero x) qone F₀ (unit t))
    (originR : Γ ⊢[PRAAx] distanceBounded (sampled g p P M zero y) qone G₀ (unit t))
    (left : Γ ⊢[PRAAx] distanceBounded (sampled f p P M a x) u F (unit t))
    (right : Γ ⊢[PRAAx] distanceBounded (sampled g p P M a y) v G (unit t)) :
    Γ ⊢[PRAAx] distanceBounded u v (pointCharge F G U+V*pointCharge F₀ G₀ U) (unit t) := by
  have origin := scaled_point f g p P M zero x y c E Bf Bg U t F₀ G₀ qone qone hP hM small
    (zero_le P) hp scale capsF capsG fourier originL originR
  have point := scaled_point f g p P M a x y c E Bf Bg U t F G u v hP hM small
    ha hp scale capsF capsG fourier left right
  exact remove_scale c u v _ _ (unit t) V (unit_positive t) hc hv bound origin point

#print axioms scaled_point
#print axioms normalized_point

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalVacuumJacobiFejerPointCompare
