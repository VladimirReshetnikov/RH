import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalVacuumFourierSelection
import IPRADerivations.Analysis.Names.FiniteOperations.Sums.Families.GaussianNamedFiniteSumFamily
import IPRADerivations.Analysis.Gamma.EulerProducts.CanonicalProducts.GaussianGammaCanonicalExponent
import IPRADerivations.Foundations.PowerTactics

/-! The original fast finite-sum clock pays the error in the Fourier
normalization witness and certifies the chosen named product is apart
from zero. -/

set_option autoImplicit false
set_option maxHeartbeats 720000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalVacuumFourierNamedSelection

open_ipra
open LeanProofs.IPRA.Analysis
open GaussianCoefficientNameBounds (unit unit_positive bounded_radius_mono)
open GaussianDominantPairAlgebra (radiusPoint)
open GaussianFastValueCut (exponent query_budget)
open GaussianGammaCanonicalExponent (constantF constant_at)
open GaussianNameEquivalence (crossEquivalent cross_diagonal_at cross_symm)
open GaussianNamedFiniteSumFamily (data nameF observation body term_at sample_at)
open GaussianRationalDistanceOrder (distance_congr distance_radius_mono)
open GaussianRationalHorner (qzero)
open GaussianRationalMetric (bounded distanceBounded)
open GaussianReconstructionRoots (distance_zero_iff)
open TerminalVacuumFourierSelection (chosen)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def precision (N : PTm n) := exponent N (num 3)

def select (f : PR 2) (t : PTm 2) (N x M : PTm n) :=
  chosen (body f t) N (pairT (precision N) x) M

private theorem observation_margin (f : PR 2) (t : PTm 2) (N x M : PTm n)
    (hM : Γ ⊢[PRAAx] le one M)
    (inversion : Γ ⊢[PRAAx] crossEquivalent (nameF f t) constantF (data N x) (radiusPoint M one)) :
    Γ ⊢[PRAAx] distanceBounded (radiusPoint M one) (observation f t (num 3) N x) M (num 4) := by
  let p : PTm n := num 3
  have close := cross_diagonal_at p (cross_symm _ _ _ _ inversion)
  have read := distance_congr (constant_at p (radiusPoint M one)) (sample_at f t p N x) (.eqRefl _) (.eqRefl _) close
  have four : Γ ⊢[PRAAx] le one (num 4) := by ipra_le!
  have paid : Γ ⊢[PRAAx] le (two*num 4) (M*unit p) := by
    have tick : Γ ⊢[PRAAx] unit p ≐ two*num 4 := by unfold unit p; ipra_pow_eq
    exact le_congr ((Common.mul_one_right (unit p)).eqTrans tick) (mul_comm _ _) (mul_le_mul_left _ hM)
  exact distance_radius_mono _ _ _ _ _ _ (unit_positive p) four paid read

/-- The selected original Fourier row has a strict observed nonzero
margin and its native name is apart from zero. -/
theorem selected (f : PR 2) (t : PTm 2) (N x M : PTm n)
    (hN : Γ ⊢[PRAAx] le one N) (hM : Γ ⊢[PRAAx] le one M)
    (inversion : Γ ⊢[PRAAx] crossEquivalent (nameF f t) constantF (data N x) (radiusPoint M one)) :
    let i := select f t N x M
    Γ ⊢[PRAAx] lt i N ⋏ neg (bounded (ap2 f (precision N) (inst2 t i x)) M (two*N)) ⋏
      neg (crossEquivalent f constantF (inst2 t i x) qzero) := by
  intro i
  let p := precision N
  let z := inst2 t i x
  let w := ap2 f p z
  let raw := inst2 (body f t) i (pairT p x)
  let D := two*N
  have read : Γ ⊢[PRAAx] raw ≐ w := term_at f t i p x
  have hit := TerminalVacuumFourierSelection.selected (body f t) N (pairT p x) M hN hM
    (observation_margin f t N x M hM inversion)
  have miss : Γ ⊢[PRAAx] neg (bounded w M D) := by
    refine .impI (.impE hit.andE₂.wk ?_)
    exact GaussianRationalReciprocal.bound_congr read.eqSymm.wk (.eqRefl _) (.eqRefl _) Prf.hyp0
  refine .andI hit.andE₁ (.andI miss (.impI ?_))
  let Δ := crossEquivalent f constantF z qzero :: Γ
  have zero : Δ ⊢[PRAAx] crossEquivalent f constantF z qzero := Prf.hyp0
  have near : Δ ⊢[PRAAx] distanceBounded w qzero two (unit p) :=
    distance_congr (.eqRefl _) (constant_at _ _) (.eqRefl _) (.eqRefl _) (cross_diagonal_at p zero)
  have hU := unit_positive (Γ := Δ) p
  have hD := Common.one_le_mul (Γ := Δ) two N (le_succ_self one) hN.wk
  have core := query_budget (Γ := Δ) N (num 3)
  have area : Δ ⊢[PRAAx] le (two*D) (M*unit p) := by
    have half : Δ ⊢[PRAAx] le (two*D) (N*unit (num 3)) := by
      have tick : Δ ⊢[PRAAx] unit (num 3) ≐ num 8 := by unfold unit; ipra_pow_eq
      have numBound : Δ ⊢[PRAAx] le (two*D) (N*num 8) := by
        ipra_le! using [D]
      exact le_congr (.eqRefl _) (congrMul (.eqRefl _) tick.eqSymm) numBound
    exact le_trans half (le_trans core
      (le_congr (Common.mul_one_right _) (mul_comm _ _) (mul_le_mul_left _ hM.wk)))
  have small := bounded_radius_mono _ _ _ _ _ hU hD area ((distance_zero_iff _ _ _ hU).iffMp near)
  exact .impE miss.wk small

#print axioms selected

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalVacuumFourierNamedSelection
