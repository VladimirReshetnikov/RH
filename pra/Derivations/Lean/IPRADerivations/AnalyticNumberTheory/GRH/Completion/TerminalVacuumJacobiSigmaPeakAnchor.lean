import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalVacuumJacobiSigmaPeakJacobi

/-! A finite smallness test at the reciprocal anchor controls a pair of windows at the stronger phase clock. -/

set_option autoImplicit false
set_option maxHeartbeats 680000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalVacuumJacobiSigmaPeakAnchor

open_ipra
open LeanProofs.IPRA.Analysis
open GaussianCoefficientNameBounds (unit unit_positive bounded_radius_mono)
open GaussianNameEquivalence (crossEquivalent cross_diagonal_at)
open GaussianNameRingLaws (zeroF zero_at)
open GaussianRationalDistanceOrder (distance_congr distance_triangle_same)
open GaussianRationalHorner (qmul)
open GaussianRationalMetric (bounded)
open GaussianRationalPowerAlgebra (qmul_commutative)
open GaussianRationalReciprocal (bounded_product_one_left bound_congr)
open GaussianRationalSyntheticDivision (qmul_congr)
open GaussianReciprocalHorner (qmul_associative qmul_one_right)
open GaussianRootSchedule (binaryLength binary_length_correct)
open TerminalVacuumJacobiCoefficient (numerator denominator coefficient_range)
open TerminalVacuumJacobiCofinal (head_mono)
open TerminalVacuumJacobiNormalizedCofinal (cost cost_positive cofinal ready)
open TerminalVacuumJacobiNormalizedLaw (scale value)
open TerminalVacuumJacobiNormalizer (scheduled_reciprocal)
open TerminalVacuumJacobiOrigin (normalizer)
open TerminalVacuumJacobiPointName (nameF data name_at)
open TerminalVacuumJacobiScheduled (tail phase gaussian coefficient paid)
open TerminalVacuumJacobiSigmaCoordinates (halfAddress)
open TerminalVacuumJacobiSigmaPeakSeparation (threshold clock separation)
open TerminalVacuumJacobiWindow (window body)
open TerminalVacuumJacobiWindowBound (uniform_bound cap)
open GaussianNameReciprocal (apart anchor)
open GaussianRationalDistanceOrder (distance_radius_mono)
open GaussianFactorBudget (power_monotone_length)
open TerminalVacuumJacobiOriginSchedule (ceiling)
open TerminalVacuumJacobiSigmaPeakJacobi (accuracy)
open private lower_den_positive from IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalVacuumJacobiNormalizer
open private ceiling_bound from IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalVacuumJacobiOriginApartUniform
open private recover from IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalVacuumJacobiSigmaPeakReadback

variable {n : ℕ} {Γ : List (Fm PTm n)}

def test (N d : PTm n) (a b : ZT n) :=
  bounded (ap2 nameF (anchor (accuracy d)) (data N d a b)) one (unit (accuracy d))

theorem small (N d : PTm n) (a b : ZT n)
    (hN : Γ ⊢[PRAAx] le one N) (hd : Γ ⊢[PRAAx] le (num 5) d)
    (hz : Γ ⊢[PRAAx] test N d a b) :
    let E := unit (anchor (accuracy d))
    let r := coefficient N d E
    let c := numerator d r
    let e := denominator r
    Γ ⊢[PRAAx] bounded (window (phase N d E+clock N c e) (gaussian N d E) N c e (succ (tail d E)) a b)
      one (threshold c e) := by
  intro E r c e
  let j := accuracy d
  let L := tail d E
  let p := phase N d E
  let q := gaussian N d E
  let s := clock N c e
  have hE := unit_positive (Γ := Γ) (anchor j)
  have hJ := unit_positive (Γ := Γ) j
  have h := paid (Γ := Γ) N d E
  have advanced : Γ ⊢[PRAAx] ready (p+s) q p q r N d (succ L) L E :=
    .andI (.andI h.andE₁.andE₁ (.andI (le_trans h.andE₁.andE₂.andE₁ (le_add_right _ _))
      h.andE₁.andE₂.andE₂)) h.andE₂
  have near := cofinal (p+s) p q q p p q q r r N d (succ L) (succ L) L L E zero a b hN hd hE advanced h
  have late : Γ ⊢[PRAAx] le (unit j) E := GaussianExponentialReference.unit_monotone (le_add_right _ _)
  have short := distance_radius_mono _ _ _ _ one _ hE hJ (mul_le_mul_left _ late) near
  have obs := bound_congr (name_at (anchor j) N d a b) (.eqRefl _) (.eqRefl _) hz
  have little := GaussianRationalDistanceOrder.norm_from_distance_same hJ short obs
  have hr := coefficient_range d r hd
  have base := h.andE₂.andE₁
  have norm := uniform_bound p q one c e (succ L) (ZT.ofNat zero) (ZT.ofNat zero) (le_refl _) hr.andE₁
    (le_trans (by ipra_le!) hr.andE₂.andE₁)
    (le_trans (head_mono _ _ (Common.one_le_mul _ _ (cost_positive d) hE)) base.andE₁)
    base.andE₂.andE₂.andE₂.andE₂
  have raw := bound_congr (recover (p+s) q N d E a b hd) (.eqRefl _) (.eqRefl _)
    (bounded_product_one_left hJ norm little)
  have ceil := ceiling_bound c e d hr.andE₁ hr.andE₂.andE₂
  have upper := power_monotone_length (num 3) (ceiling c e) (succ d) (by ipra_le!) ceil
  have pay := (binary_length_correct (Γ := Γ) (cap*(one+two)*(num 128*pw (num 3) (succ d)))).andE₁
  have ht : Γ ⊢[PRAAx] le one (threshold c e) :=
    Common.one_le_mul _ _ (by ipra_le!) (lower_den_positive c e)
  exact bounded_radius_mono _ _ _ _ _ hJ ht
    (le_trans (Common.mul_le_mul (mul_le_mul_left cap (by ipra_le!)) (mul_le_mul_left _ upper))
      (le_congr (.eqRefl _) (one_mul _).eqSymm pay)) raw

#print axioms small

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalVacuumJacobiSigmaPeakAnchor
