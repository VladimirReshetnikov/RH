import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalVacuumJacobiCofinalMode

/-! The contour transport and beta-period relation combine into
the actual adjacent multiplier of the one-variable Jacobi recurrence. -/

set_option autoImplicit false

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalVacuumJacobiFourierCoefficientStep

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.DiophantineNumberTheory.SignedEuclidean (remainder_range)
open CharacterRootPhaseCutoffs (phasePrecisionFloor)
open CharacterRootWrappedProduct (root_sample_bounded)
open GaussianCoefficientNameBounds (unit unit_positive)
open GaussianEulerDecayGlobalIncrement (product_observation observation_bound)
open GaussianEulerDecayMesh (observation observation_numerator_congr observation_rescale)
open GaussianExponentialReference (unit_monotone)
open GaussianNameArithmetic (product_distance)
open GaussianRationalDistanceOrder (distance_congr distance_radius_mono_den distance_symmetric distance_triangle_same)
open GaussianRationalHorner (qmul)
open GaussianRationalMetric (bounded distanceBounded)
open GaussianRationalPowerAlgebra (qmul_commutative qmul_shuffle)
open GaussianRationalReciprocal (bounded_product_one_right)
open GaussianRationalRoundedPower (distance_mul_left_one)
open GaussianReciprocalHorner (qmul_associative)
open TerminalVacuumJacobiCofinalMode (sample sample_bound)
open TerminalVacuumJacobiGaugeSamples (rotation)
open TerminalVacuumJacobiOrigin (odd timeDenominator)
open TerminalVacuumJacobiModeRecurrence (step stepTime budget)
open TerminalVacuumJacobiSummand (order_positive phaseOrder)
open TerminalVacuumSignedPhaseAdd (phase_product)
open TerminalVacuumSignedPhaseMod (phase_congr)

variable {n : ℕ} {Γ : List (Fm PTm n)}
local notation "C" => pw (num 3) (num 8)

def betaHalf (p q c e : PTm n) := sample p q c e (num 4)
def betaMode (p q c e j : PTm n) := sample p q c e (num 4*odd j)

/-- The product of the beta-period constants has the actual radial
and phase arguments at the adjacent Jacobi frequency. -/
theorem beta_product (p q c e j t : PTm n)
    (he : Γ ⊢[PRAAx] le one e) (hp : Γ ⊢[PRAAx] le (phasePrecisionFloor t) p)
    (hq : Γ ⊢[PRAAx] le t q) :
    Γ ⊢[PRAAx] distanceBounded (qmul (betaHalf p q c e) (betaMode p q c e j))
      (step p q c e j) budget (unit t) := by
  let P := phaseOrder (one : PTm n)
  let D := timeDenominator e
  let A := c*num 4
  let B := c*(num 4*odd j)
  let T := c*stepTime j
  let a : ZT n := ZT.ofNat (num 4)
  let b := ZT.ofNat (num 4*odd j)
  let k := ZT.ofNat (stepTime j)
  let u := rotation p one a
  let v := rotation p one b
  have hD : Γ ⊢[PRAAx] le one D := Common.one_le_mul (num 4) e (by ipra_le!) he
  have hP := order_positive (Γ := Γ) one (le_refl one)
  have hU := unit_positive (Γ := Γ) t
  have ramp : Γ ⊢[PRAAx] A*D+B*D ≐ T*D := by unfold A B T stepTime odd; ipra_ring
  have eq := (observation_numerator_congr _ _ (D*D) q ramp).eqTrans (observation_rescale T D D q hD hD)
  have rad := distance_symmetric _ _ _ _ (unit_positive q)
    (distance_congr eq (.eqRefl _) (.eqRefl _) (.eqRefl _) (product_observation q A D B D hD hD))
  have turns : Γ ⊢[PRAAx] ZT.eq (a+b-k) (ZT.ofNat P*ZT.ofNat zero) := by ipra_lc [a,b,k,stepTime,odd]
  have phase := distance_congr (.eqRefl _) (phase_congr p P _ _ _ hP turns) (.eqRefl _) (.eqRefl _)
    (phase_product p P t a b hP hp)
  have bound (i : ZT n) : Γ ⊢[PRAAx] bounded (rotation p one i) C one :=
    root_sample_bounded p P _ hP (le_of_lt (remainder_range _ _ hP))
  have uv := bounded_product_one_right (le_refl one) (bound a) (bound b)
  have compare := product_distance _ (observation T D q) _ _ _ _ _ _ _ hU
    (distance_radius_mono_den hU (unit_monotone hq) rad) phase uv (observation_bound q T D hD)
  exact distance_congr (qmul_shuffle (observation A D q) u (observation B D q) v).eqSymm
    (.eqRefl _) (.eqRefl _) (.eqRefl _) compare

/-- One vertical contour comparison and the period-frequency
comparison suffice to move a Fourier coefficient one step. -/
theorem coefficient_step (p q c e j t lower upper next U V M : PTm n)
    (he : Γ ⊢[PRAAx] le one e) (hp : Γ ⊢[PRAAx] le (phasePrecisionFloor t) p)
    (hq : Γ ⊢[PRAAx] le t q) (cap : Γ ⊢[PRAAx] bounded lower M one)
    (transport : Γ ⊢[PRAAx] distanceBounded upper (qmul (betaMode p q c e j) lower) U (unit t))
    (period : Γ ⊢[PRAAx] distanceBounded (qmul (betaHalf p q c e) upper) next V (unit t)) :
    Γ ⊢[PRAAx] distanceBounded next (qmul (step p q c e j) lower)
      (V+(two*C)*U+M*budget) (unit t) := by
  let a := betaHalf p q c e
  let b := betaMode p q c e j
  let h := unit_positive (Γ := Γ) t
  have mid := distance_mul_left_one h (sample_bound p q c e (num 4) he) transport
  have first := distance_triangle_same _ _ _ _ _ _ h (distance_symmetric _ _ _ _ h period) mid
  have core := distance_mul_left_one h cap (beta_product p q c e j t he hp hq)
  have left := (qmul_commutative (Γ := Γ) lower (qmul a b)).eqTrans (qmul_associative a b lower)
  have last := distance_congr left (qmul_commutative lower (step p q c e j)) (.eqRefl _) (.eqRefl _) core
  exact distance_triangle_same _ _ _ _ _ _ h first last

#print axioms beta_product
#print axioms coefficient_step

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalVacuumJacobiFourierCoefficientStep
