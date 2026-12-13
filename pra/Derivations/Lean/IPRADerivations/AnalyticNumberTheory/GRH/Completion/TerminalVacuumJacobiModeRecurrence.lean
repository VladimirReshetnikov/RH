import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalVacuumJacobiOrigin
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalVacuumJacobiGaugeSamples

/-! The actual principal Jacobi coefficients at frequencies
±(j+1/2) satisfy the same adjacent recurrence. The literal multiplier
for the outward step is exp(2πiβ(j+1)). -/

set_option autoImplicit false

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalVacuumJacobiModeRecurrence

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
open GaussianRationalDistanceOrder (distance_congr distance_radius_mono_den distance_symmetric)
open GaussianRationalHorner (qmul)
open GaussianRationalMetric (bounded distanceBounded)
open GaussianRationalPowerAlgebra (qmul_shuffle)
open GaussianRationalReciprocal (bounded_product_one_right)
open TerminalVacuumJacobiGaugeSamples (rotation)
open TerminalVacuumJacobiOrigin (odd time timeDenominator term phase spatial)
open TerminalVacuumSignedPhaseAdd (phase_product)
open TerminalVacuumSignedPhaseMod (phase_congr)
open TerminalVacuumJacobiSummand (phaseOrder order_positive)

variable {n : ℕ} {Γ : List (Fm PTm n)}
local notation "C" => pw (num 3) (num 8)

def stepTime (j : PTm n) := num 8*succ j
def step (p q c e j : PTm n) :=
  qmul (observation (c*stepTime j) (timeDenominator e) q) (rotation p one (ZT.ofNat (stepTime j)))
def budget : PTm n := num 10*(C*C)+two*TerminalVacuumSignedPhaseAdd.budget

ipra_subst stepTime
ipra_subst step [TerminalVacuumJacobiOrigin.subst_timeDenominator,ZT.subst_ofNat]
ipra_subst budget [TerminalVacuumSignedPhaseAdd.subst_budget,pw]

theorem square_step (j : PTm n) :
    Γ ⊢[PRAAx] stepTime j+odd j*odd j ≐ odd (succ j)*odd (succ j) := by
  unfold stepTime odd
  ipra_ring

private theorem time_positive (e : PTm n) (he : Γ ⊢[PRAAx] le one e) :
    Γ ⊢[PRAAx] le one (timeDenominator e) :=
  Common.one_le_mul _ _ (by ipra_le!) he

private theorem radial_step (q c e j : PTm n) (he : Γ ⊢[PRAAx] le one e) :
    Γ ⊢[PRAAx] distanceBounded
      (qmul (observation (c*stepTime j) (timeDenominator e) q) (spatial q c e j))
      (spatial q c e (succ j)) (num 10) (unit q) := by
  let D := timeDenominator e
  let A := c*stepTime j
  let B := time c j
  let T := time c (succ j)
  have hD := time_positive e he
  have h : Γ ⊢[PRAAx] A*D+B*D ≐ T*D := by
    unfold A B T time stepTime odd
    ipra_ring
  have read := (observation_numerator_congr _ _ (D*D) q h).eqTrans (observation_rescale T D D q hD hD)
  exact distance_symmetric _ _ _ _ (unit_positive q)
    (distance_congr read (.eqRefl _) (.eqRefl _) (.eqRefl _) (product_observation q A D B D hD hD))

private theorem angle_step (p j t : PTm n) (late : Γ ⊢[PRAAx] le (phasePrecisionFloor t) p) :
    Γ ⊢[PRAAx] distanceBounded
      (qmul (rotation p one (ZT.ofNat (stepTime j))) (phase p j)) (phase p (succ j))
      TerminalVacuumSignedPhaseAdd.budget (unit t) := by
  let P := phaseOrder (one : PTm n)
  let T := ZT.ofNat (stepTime j)
  let X := ZT.ofNat (odd j*odd j)
  let Y := ZT.ofNat (odd (succ j)*odd (succ j))
  have hP := order_positive (Γ := Γ) one (le_refl one)
  have turns : Γ ⊢[PRAAx] ZT.eq (T+X-Y) (ZT.ofNat P*ZT.ofNat zero) := by
    ipra_lc [T,X,Y,P] natEq (square_step (Γ := Γ) j)
  have eq := phase_congr p P (T+X) Y _ hP turns
  exact distance_congr (.eqRefl _) eq (.eqRefl _) (.eqRefl _) (phase_product p P t T X hP late)

private theorem angular_bound (p : PTm n) (i : ZT n) :
    Γ ⊢[PRAAx] bounded (rotation p one i) C one := by
  have P := order_positive (Γ := Γ) one (le_refl one)
  exact root_sample_bounded p _ _ P (le_of_lt (remainder_range _ _ P))

theorem uniform_term_bound (p q c e j : PTm n) (he : Γ ⊢[PRAAx] le one e) :
    Γ ⊢[PRAAx] bounded (term p q c e j) (two*C) one :=
  bounded_product_one_right (le_refl one) (observation_bound q _ _ (time_positive e he))
    (angular_bound p (ZT.ofNat (odd j*odd j)))

/-- The next literal coefficient is the current one multiplied by
the adjacent Gaussian and phase recurrence sample. -/
theorem next_term (p q c e j t : PTm n) (he : Γ ⊢[PRAAx] le one e)
    (hp : Γ ⊢[PRAAx] le (phasePrecisionFloor t) p) (hq : Γ ⊢[PRAAx] le t q) :
    Γ ⊢[PRAAx] distanceBounded (qmul (step p q c e j) (term p q c e j))
      (term p q c e (succ j)) budget (unit t) := by
  let A := observation (c*stepTime j) (timeDenominator e) q
  let B := spatial q c e j
  let u := rotation p one (ZT.ofNat (stepTime j))
  let v := phase p j
  have ht := unit_positive (Γ := Γ) t
  have real := distance_radius_mono_den ht (unit_monotone hq) (radial_step q c e j he)
  have angle := angle_step p j t hp
  have both := bounded_product_one_right (Γ := Γ) (le_refl one) (angular_bound p (ZT.ofNat (stepTime j)))
    (angular_bound p (ZT.ofNat (odd j*odd j)))
  have cap := observation_bound q (time c (succ j)) (timeDenominator e) (time_positive e he)
  have read := qmul_shuffle (Γ := Γ) A u B v
  exact distance_congr read.eqSymm (.eqRefl _) (.eqRefl _) (.eqRefl _)
    (product_distance _ _ _ _ _ _ _ _ _ ht real angle both cap)

#print axioms square_step
#print axioms uniform_term_bound
#print axioms next_term

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalVacuumJacobiModeRecurrence
