import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalVacuumJacobiSigmaPeakReadback

/-! Two Jacobi sections separated by half a period have no simultaneous zero on any signed rational mesh. -/

set_option autoImplicit false
set_option maxHeartbeats 680000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalVacuumJacobiSigmaPeakJacobi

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
open GaussianFactorBudget (power_monotone_length)
open TerminalVacuumJacobiOriginSchedule (ceiling)
open private lower_den_positive from IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalVacuumJacobiNormalizer
open private ceiling_bound from IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalVacuumJacobiOriginApartUniform

variable {n : ℕ} {Γ : List (Fm PTm n)}

def accuracy (d : PTm n) := binaryLength (cap*(one+two)*(num 128*pw (num 3) (succ d)))

private theorem small (N d x : PTm n) (a b : ZT n)
    (hN : Γ ⊢[PRAAx] le one N) (hd : Γ ⊢[PRAAx] le (num 5) d)
    (hz : Γ ⊢[PRAAx] crossEquivalent nameF zeroF (data N d a b) x) :
    let E := unit (accuracy d)
    let r := coefficient N d E
    let c := numerator d r
    let e := denominator r
    Γ ⊢[PRAAx] bounded (window (phase N d E+clock N c e) (gaussian N d E) N
      c e (succ (tail d E)) a b) one (threshold c e) := by
  intro E r c e
  have hr := coefficient_range d r hd
  have ceil := ceiling_bound c e d hr.andE₁ hr.andE₂.andE₂
  have upper := power_monotone_length (num 3) (ceiling c e) (succ d) (by ipra_le!) ceil
  have pay := (binary_length_correct (Γ := Γ) (cap*(one+two)*(num 128*pw (num 3) (succ d)))).andE₁
  have ht : Γ ⊢[PRAAx] le one (threshold c e) :=
    Common.one_le_mul _ _ (by ipra_le!) (lower_den_positive c e)
  exact bounded_radius_mono _ _ _ _ _ (unit_positive (accuracy d)) ht
    (le_trans (mul_le_mul_left _ (mul_le_mul_left _ upper)) (le_congr (.eqRefl _) (one_mul _).eqSymm pay))
    (TerminalVacuumJacobiSigmaPeakReadback.small (accuracy d) N d (clock N c e) x a b hN hd hz)

theorem jacobi_separation (B d x y : PTm n) (a b : ZT n)
    (hB : Γ ⊢[PRAAx] le one B) (hd : Γ ⊢[PRAAx] le (num 5) d) :
    Γ ⊢[PRAAx] neg (crossEquivalent nameF zeroF (data (two*B) d a b) x ⋏
      crossEquivalent nameF zeroF (data (two*B) d (halfAddress B a) b) y) := by
  refine .impI ?_
  let N := two*B
  let E := unit (accuracy d)
  let r := coefficient N d E
  let c := numerator d r
  let e := denominator r
  let L := succ ((num 36*pw (num 3) (num 8))*(cost d*E))
  let A := crossEquivalent nameF zeroF (data N d a b) x ⋏
    crossEquivalent nameF zeroF (data N d (halfAddress B a) b) y
  have both : A :: Γ ⊢[PRAAx] A := Prf.hyp0
  have hN := Common.one_le_mul _ _ Common.one_le_two hB
  have hr := coefficient_range d r hd
  have bad := separation (phase N d E+clock N c e) (gaussian N d E) B c e L a b
    hB.wk hr.andE₁.wk hr.andE₂.andE₁.wk (le_add_left _ _)
    (paid (Γ := A :: Γ) N d E).andE₂.andE₂.andE₂
    (small N d x a b hN.wk hd.wk both.andE₁)
    (small N d y (halfAddress B a) b hN.wk hd.wk both.andE₂)
  exact succ_ne_zero (le_antisymm bad (zero_le _))

#print axioms jacobi_separation

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalVacuumJacobiSigmaPeakJacobi
