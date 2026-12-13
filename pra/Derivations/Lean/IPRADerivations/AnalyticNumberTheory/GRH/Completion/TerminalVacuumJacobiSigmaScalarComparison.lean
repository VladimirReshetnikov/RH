import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalVacuumJacobiSigmaWeightTransfer

/-! Compare two fixed multipliers via a pair of normalized
observations. The two auxiliary quotients may depend arbitrarily
on the precision. Only the fixed multiplier bounds enter the cost. -/

set_option autoImplicit false
set_option maxHeartbeats 320000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalVacuumJacobiSigmaScalarComparison

open_ipra
open LeanProofs.IPRA.Analysis
open GaussianCoefficientNameBounds (unit unit_positive)
open GaussianEuclideanDistanceName (pointCN)
open GaussianExponentialReference (unit_monotone)
open GaussianFastValueCut (exponent)
open GaussianNameArithmetic (multiplyF multiplyData multiplyModulus multiply_at multiply_canonical)
open GaussianNameBounds (U sample_bound)
open GaussianNameEquivalence (crossEquivalent cross_diagonal_at point_at_later)
open GaussianRationalDistanceOrder (distance_symmetric distance_congr distance_radius_mono_den distance_triangle_same)
open GaussianRationalHorner (qmul_canonical)
open GaussianRationalMetric (distanceBounded)
open GaussianRationalReciprocal (qone)
open GaussianRationalRoundedPower (distance_mul_left_one)
open GaussianReciprocalHorner (qmul_one_right)
open TerminalVacuumJacobiSigmaChartZero (inverseF inverseData)
open TerminalVacuumJacobiSigmaNormalize (scalarF scalar damping damping_name)
open TerminalVacuumJacobiSigmaUniformUnit (inverse_name)
open TerminalVacuumJacobiChartOverlap (tF)
open private recode_fixed from IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalVacuumJacobiQuotientName

variable {n : ℕ} {Γ : List (Fm PTm n)}

def cost (d H : PTm n) := U scalarF (scalar d H)*one+two
def budget (d H L : PTm n) := (cost d H+two)+cost d L

theorem scalar_name (d H : PTm n) (hd : Γ ⊢[PRAAx] le (num 5) d) :
    Γ ⊢[PRAAx] pointCN scalarF (scalar d H) :=
  GaussianNameArithmetic.multiply_fast _ _ _ _ (damping_name _ _ hd) (inverse_name _ _ hd)

def tick (f : PR 2) (d H x j : PTm n) := exponent (multiplyModulus scalarF f (scalar d H) x) j

private theorem approximate (f : PR 2) (d H x t j : PTm n)
    (hd : Γ ⊢[PRAAx] le (num 5) d) (late : Γ ⊢[PRAAx] le t j)
    (h : Γ ⊢[PRAAx] distanceBounded (ap2 f (tick f d H x j) x) qone one (unit t)) :
    Γ ⊢[PRAAx] distanceBounded (ap2 (multiplyF scalarF f) j (multiplyData scalarF f (scalar d H) x))
      (ap2 scalarF t (scalar d H)) (cost d H) (unit t) := by
  let k := tick f d H x j
  let z := scalar d H
  have tk : Γ ⊢[PRAAx] le t k := le_trans late (le_add_right _ _)
  have hu := unit_positive (Γ := Γ) t
  have hF := scalar_name d H hd
  have near := distance_mul_left_one hu (sample_bound scalarF z k hF) h
  have can := multiply_canonical (Γ := Γ) tF inverseF (damping d H) (inverseData d H) k
  have read := (multiply_at (Γ := Γ) scalarF f z x j).eqTrans
    (recode_fixed _ (qmul_canonical (ap2 scalarF k z) (ap2 f k x)))
  exact distance_triangle_same _ _ _ _ _ _ hu
    (distance_congr read.eqSymm (qmul_one_right _ can) (.eqRefl _) (.eqRefl _) near)
    (point_at_later scalarF z t k hF tk)

theorem compare (f : PR 2) (d H L x y t j : PTm n)
    (hd : Γ ⊢[PRAAx] le (num 5) d) (late : Γ ⊢[PRAAx] le t j)
    (left : Γ ⊢[PRAAx] distanceBounded (ap2 f (tick f d H x j) x) qone one (unit t))
    (right : Γ ⊢[PRAAx] distanceBounded (ap2 f (tick f d L y j) y) qone one (unit t))
    (eq : Γ ⊢[PRAAx] crossEquivalent (multiplyF scalarF f) (multiplyF scalarF f)
      (multiplyData scalarF f (scalar d H) x) (multiplyData scalarF f (scalar d L) y)) :
    Γ ⊢[PRAAx] distanceBounded (ap2 scalarF t (scalar d H)) (ap2 scalarF t (scalar d L))
      (budget d H L) (unit t) := by
  have hu := unit_positive (Γ := Γ) t
  have a := approximate f d H x t j hd late left
  have b := approximate f d L y t j hd late right
  have same := distance_radius_mono_den hu (unit_monotone late) (cross_diagonal_at j eq)
  exact distance_triangle_same _ _ _ _ _ _ hu
    (distance_triangle_same _ _ _ _ _ _ hu (distance_symmetric _ _ _ _ hu a) same) b

#print axioms scalar_name
#print axioms compare

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalVacuumJacobiSigmaScalarComparison
