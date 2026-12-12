import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalVacuumJacobiWindowLaw
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalVacuumJacobiNormalizer

/-! Divide the literal finite Jacobi window by its proved nonzero
origin value. The independent origin clocks preserve the degree-one
multiplier, with their reciprocal radius paid in the phase clock. -/

set_option autoImplicit false

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalVacuumJacobiNormalizedLaw

open_ipra
open LeanProofs.IPRA.Analysis
open CharacterRootPhaseCutoffs (phasePrecisionFloor)
open GaussianCoefficientNameBounds (unit unit_positive bounded_radius_mono)
open GaussianRationalDistanceOrder (distance_congr distance_radius_mono)
open GaussianRationalHorner (qmul)
open GaussianRationalLowerBounds (inverse_bound)
open GaussianRationalMetric (bounded distanceBounded)
open GaussianRationalPowerAlgebra (qmul_commutative)
open GaussianRationalReciprocal (qone reciprocal)
open GaussianRationalRoundedPower (distance_mul_left_one)
open GaussianRationalSyntheticDivision (qmul_congr)
open GaussianReciprocalHorner (qmul_associative)
open GaussianRootSchedule (binaryLength binary_length_correct)
open GaussianExponentialReference (unit_monotone)
open TerminalVacuumJacobiLatticeLaw (displace multiplier)
open TerminalVacuumJacobiLatticeRows (rowBudget)
open TerminalVacuumJacobiNormalizer (phaseFloor gaussianClock nonzero_normalizer scheduled_reciprocal)
open TerminalVacuumJacobiOrigin (normalizer)
open TerminalVacuumJacobiOriginSchedule (lowerDenominator)
open TerminalVacuumJacobiWindow (window)
open TerminalVacuumJacobiWindowLaw (window_lattice_shift)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def scale (r s c d L : PTm n) := reciprocal (normalizer r s c d (succ L))

def value (p q r s N c d K L : PTm n) (a b : ZT n) :=
  qmul (scale r s c d L) (window p q N c d K a b)

def inverseBudget (c d : PTm n) := two*(num 32*lowerDenominator c d)

def clock (c d K E : PTm n) :=
  phasePrecisionFloor (binaryLength (inverseBudget c d*(K*rowBudget)*E))

private theorem inverse_budget_positive (c d : PTm n) :
    Γ ⊢[PRAAx] le one (inverseBudget c d) := by
  have hB : Γ ⊢[PRAAx] le one (lowerDenominator c d) :=
    GaussianFactorBudget.power_positive _ _ (by ipra_le!)
  exact Common.one_le_mul two _ Common.one_le_two (Common.one_le_mul _ _ (by ipra_le!) hB)

/-- The literal normalized value at zero is exactly one at the
normalizer's own computed finite clocks. -/
theorem value_at_origin (p q c d L : PTm n) (hd : Γ ⊢[PRAAx] le one d)
    (hScale : Γ ⊢[PRAAx] le (two*d) c)
    (pLate : Γ ⊢[PRAAx] le (phaseFloor n) p)
    (qLate : Γ ⊢[PRAAx] le (binaryLength (gaussianClock c d L)) q) :
    Γ ⊢[PRAAx] value p q p q one c d (succ L) L (ZT.ofNat zero) (ZT.ofNat zero) ≐ qone :=
  (qmul_commutative (scale p q c d L) (normalizer p q c d (succ L))).eqTrans
    (scheduled_reciprocal p q c d L hd hScale pLate qLate)

/-- The exact sampled torus coordinates obey the normalized degree-one
law cofinally, with a computed sufficient phase clock. -/
theorem normalized_lattice_shift (p q r s N c d K L E : PTm n) (a b u v : ZT n)
    (hN : Γ ⊢[PRAAx] le one N) (hd : Γ ⊢[PRAAx] le one d)
    (hScale : Γ ⊢[PRAAx] le (two*d) c) (hE : Γ ⊢[PRAAx] le one E)
    (rLate : Γ ⊢[PRAAx] le (phaseFloor n) r)
    (sLate : Γ ⊢[PRAAx] le (binaryLength (gaussianClock c d L)) s)
    (late : Γ ⊢[PRAAx] le (clock c d K E) p) :
    Γ ⊢[PRAAx] distanceBounded
      (value p q r s N c d K L (displace N a u) (displace N b v))
      (qmul (multiplier p N a b u v) (value p q r s N c d K L a b)) one E := by
  let B := inverseBudget c d
  let t := binaryLength (B*(K*rowBudget)*E)
  let z := normalizer r s c d (succ L)
  let Z := scale r s c d L
  let m := multiplier p N a b u v
  let W := window p q N c d K a b
  have hB := inverse_budget_positive (Γ := Γ) c d
  have fortyTwo : Γ ⊢[PRAAx] le one (num 42) := by ipra_le!
  have sPaid := le_trans (binary_length_correct (Γ := Γ) (gaussianClock c d L)).andE₁ (unit_monotone sLate)
  have nz := nonzero_normalizer r s c d L hd hScale rLate sPaid
  have inv := inverse_bound z (num 42) B fortyTwo hB nz
  have ZBound : Γ ⊢[PRAAx] bounded Z B one :=
    bounded_radius_mono _ _ _ _ _ fortyTwo (le_refl one)
      (mul_le_mul_left B fortyTwo) inv
  have raw := window_lattice_shift p q N c d K t a b u v hN hd late
  have scaled := distance_mul_left_one (unit_positive t) ZBound raw
  have e : Γ ⊢[PRAAx] qmul Z (qmul m W) ≐ qmul m (qmul Z W) :=
    (qmul_associative Z m W).eqSymm.eqTrans
      ((qmul_congr (qmul_commutative Z m) (.eqRefl W)).eqTrans (qmul_associative m Z W))
  have budget := (binary_length_correct (Γ := Γ) (B*(K*rowBudget)*E)).andE₁
  exact distance_radius_mono _ _ _ _ _ _ (unit_positive t) hE
    (le_congr (.eqRefl _) (one_mul _).eqSymm budget)
    (distance_congr (.eqRefl _) e (.eqRefl _) (.eqRefl _) scaled)

#print axioms value_at_origin
#print axioms normalized_lattice_shift

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalVacuumJacobiNormalizedLaw
