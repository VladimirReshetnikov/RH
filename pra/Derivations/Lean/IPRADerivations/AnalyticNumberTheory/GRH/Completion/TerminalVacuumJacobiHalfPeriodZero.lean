import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalVacuumJacobiHalfPeriodWindow
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalVacuumJacobiHermitianSection
import IPRADerivations.Core.BinderTactics

/-! The original normalized Jacobi name vanishes at the rational
half-period. Undoing its Hermitian weight preserves the named zero. -/

set_option autoImplicit false
set_option maxHeartbeats 115000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalVacuumJacobiHalfPeriodZero

open_ipra
open LeanProofs.IPRA.Analysis
open GaussianCoefficientNameBounds (unit subst_unit unit_positive)
open GaussianNameArithmetic (multiplyData multiply_equivalent)
open GaussianNameEquivalence (crossEquivalent cross_to_diagonal cross_refl cross_trans diagonalEquivalent diagonal_to_cross)
open GaussianNameReciprocal (inverse_bound name_fast)
open GaussianNameRingLaws (zeroF zero_at zero_fast multiply_zero_right)
open GaussianRationalDistanceOrder (distance_congr distance_radius_mono distance_triangle_same)
open GaussianRationalHorner (qzero)
open GaussianRationalMetric (distanceBounded)
open GaussianRationalReciprocal (bounded_product_one_left)
open GaussianRootSchedule (binaryLength binary_length_correct)
open MetricTactics (distance_zero_of_bounded)
open TerminalVacuumJacobiChartOverlap (tF jF jData)
open TerminalVacuumJacobiCoefficient (numerator denominator coefficient_range)
open TerminalVacuumJacobiHalfPeriodPhase (rowCost clock)
open TerminalVacuumJacobiHermitianSection
  (factorData factorHeight factor_name factor_apart inverseData inverseF sectionData sectionF)
open TerminalVacuumJacobiNormalizedCofinal (ready)
open TerminalVacuumJacobiNormalizedLaw (value)
open TerminalVacuumJacobiOriginApartUniform (cap apart_at cap_positive)
open TerminalVacuumJacobiScheduled (coefficient phase gaussian tail observation paid)

variable {n : ℕ} {Γ : List (Fm PTm n)}
local notation "Z0" => ZT.ofNat zero
local notation "Z1" => ZT.ofNat one

/-- Compare the original computed observation with an independent
phase refinement before charging the real half-period cancellation. -/
theorem observation_zero (d j : PTm n) (hd : Γ ⊢[PRAAx] le (num 5) d) :
    Γ ⊢[PRAAx] distanceBounded (observation two d (unit j) Z1 Z0) qzero two (unit j) := by
  let E := unit j
  let p := phase two d E
  let q := gaussian two d E
  let r := coefficient two d E
  let L := tail d E
  let K := succ L
  let c := numerator d r
  let e := denominator r
  let A := cap d*(K*rowCost)
  let t := j+binaryLength A
  let p' := p+clock t
  have original : Γ ⊢[PRAAx] ready p q p q r two d K L E := paid two d E
  have old := original.andE₁
  have later : Γ ⊢[PRAAx] ready p' q p q r two d K L E :=
    .andI (.andI old.andE₁ (.andI (le_trans old.andE₂.andE₁ (le_add_right _ _)) old.andE₂.andE₂))
      original.andE₂
  have hE := unit_positive (Γ := Γ) j
  have he := (coefficient_range d r hd).andE₁
  have value_close := TerminalVacuumJacobiNormalizedCofinal.cofinal p p' q q p p q q r r two d
    K K L L E zero Z1 Z0 Common.one_le_two hd hE original later
  have collapsed := TerminalVacuumJacobiHalfPeriodWindow.window_bound p' q c e t K he (le_add_left _ _)
  have inverse := inverse_bound _ _ (cap_positive d) (apart_at d r p q L hd
    original.andE₂.andE₂.andE₁ original.andE₂.andE₂.andE₂)
  have distance := distance_zero_of_bounded (unit_positive t)
    (bounded_product_one_left (unit_positive t) inverse collapsed)
  have price : Γ ⊢[PRAAx] le (A*E) (one*unit t) := by
    have h := (binary_length_correct (Γ := Γ) A).andE₁
    have factor : Γ ⊢[PRAAx] one*unit t ≐ unit (binaryLength A)*E :=
      (one_mul (unit t)).eqTrans ((pw_add two j (binaryLength A)).eqTrans (mul_comm _ _))
    exact le_congr (.eqRefl _) factor.eqSymm (mul_le_mul_right E h)
  have close := distance_radius_mono _ _ A (unit t) one E (unit_positive t) hE price distance
  exact distance_congr (.eqRefl _) (.eqRefl _) ((add_succ one zero).eqTrans (congrSucc (add_zero one))) (.eqRefl _)
    (distance_triangle_same (observation two d E Z1 Z0) (value p' q p q two c e K L Z1 Z0)
      qzero one one E hE value_close close)

/-- The normalized Fourier name at the half-period is the genuine
constant zero name, with separate observation clocks. -/
theorem point_zero (d x : PTm n) (hd : Γ ⊢[PRAAx] le (num 5) d) :
    Γ ⊢[PRAAx] crossEquivalent jF zeroF (jData two d Z1 Z0) x := by
  have h := TerminalVacuumJacobiPointName.point_name two d Z1 Z0 Common.one_le_two hd
  apply diagonal_to_cross _ _ _ _ h (zero_fast x)
  unfold diagonalEquivalent
  ipra_enter with [hd] using [jData,TerminalVacuumJacobiPointName.subst_data,
    ZT.subst_ofNat,PTm.subst_zero,PTm.subst_succ,two,one]
  ipra_scope j sh Δ
  exact distance_congr (TerminalVacuumJacobiPointName.name_at j two (sh d) Z1 Z0).eqSymm
    (zero_at j (sh x)).eqSymm (.eqRefl _) (.eqRefl _) (observation_zero (sh d) j hd)

/-- The corresponding holomorphic degree-one section has zero at
this half-period, which becomes the translated sigma origin. -/
theorem section_zero (d x : PTm n) (hd : Γ ⊢[PRAAx] le (num 5) d) :
    Γ ⊢[PRAAx] crossEquivalent sectionF zeroF (sectionData two d Z1 Z0) x := by
  let T := factorData two d Z1 Z0
  let U := inverseData two d Z1 Z0
  let V := jData two d Z1 Z0
  have fast := name_fast tF (factorHeight d Z1 Z0) T (factor_name two d Z1 Z0 Common.one_le_two hd)
    (factor_apart two d Z1 Z0 Common.one_le_two hd)
  have jfast := TerminalVacuumJacobiPointName.point_name two d Z1 Z0 Common.one_le_two hd
  have step := multiply_equivalent inverseF inverseF jF zeroF U U V x fast fast jfast (zero_fast x)
    (cross_to_diagonal _ _ _ _ (cross_refl _ _ fast)) (cross_to_diagonal _ _ _ _ (point_zero d x hd))
  exact cross_trans _ _ _ _ _ _ step (multiply_zero_right inverseF U x x)

#print axioms observation_zero
#print axioms point_zero
#print axioms section_zero

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalVacuumJacobiHalfPeriodZero
