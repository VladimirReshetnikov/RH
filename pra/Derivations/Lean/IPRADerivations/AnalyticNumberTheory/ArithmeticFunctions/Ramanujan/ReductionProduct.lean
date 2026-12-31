import IPRADerivations.AnalyticNumberTheory.ArithmeticFunctions.Ramanujan.ReductionReadout
import IPRADerivations.AnalyticNumberTheory.ArithmeticFunctions.Ramanujan.ReductionRead

/-! The companion reduction reproduces every periodic Ramanujan column from
its first φ(q) translates. The coefficient matrix acts on the right. -/

set_option autoImplicit false
set_option maxHeartbeats 180000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadNeighborTraceReduction

open_ipra
open LeanProofs.IPRA.Analysis

open LeanProofs.IPRA.AnalyticNumberTheory.Totient (phi)
open GaussianPolynomialDeterminantTerms (cell subst_cell)
open GaussianRationalHorner (qmul)
open GaussianRationalRowElimination (subst_shape)
open GaussianRationalRightMapRank (rightMap)
open GaussianRationalSyntheticDivision (qmul_congr)
open SpreadNeighborCyclotomic (traceProduct read_scan powerBasis form subst_powerBasis subst_form
  factorScan factorCount subst_factorScan subst_factorCount)
open TerminalVacuumCyclotomicEvaluation (coeffBody)

variable {n : ℕ} {Γ : List (Fm PTm n)} {q i j r : PTm n}

def full (q : PTm n) := form (factorScan (factorCount q) q)
def core (q : PTm n) := form (powerBasis q)

ipra_subst full [subst_form,subst_factorScan,subst_factorCount]
ipra_subst core [subst_form,subst_powerBasis]

theorem core_shape (q : PTm n) :
    Γ ⊢[PRAAx] GaussianRationalRowElimination.shape (core q) (phi q) (phi q) := by
  unfold core powerBasis SpreadNeighborCyclotomic.restrict SpreadNeighborCyclotomic.merge
  ipra_rw [SpreadNeighborCyclotomic.form_at] using [subst_shape]
  exact GaussianRationalFiberVandermonde.table_scalar_shape _ _ _ _

theorem full_at (hq : Γ ⊢[PRAAx] le one q)
    (hi : Γ ⊢[PRAAx] lt i q) (hj : Γ ⊢[PRAAx] lt j q) :
    Γ ⊢[PRAAx] cell (full q) i j ≐ traceProduct q i j := by
  have h := read_scan i j hq
  have e := Common.pos_of_one_le hq
  ipra_rw [(Division.div_mod_of_lt e hi).andE₂,(Division.div_mod_of_lt e hj).andE₂] at h using [subst_cell]
  exact h

theorem weight_at (hq : Γ ⊢[PRAAx] le one q) (hi : Γ ⊢[PRAAx] le i q)
    (hj : Γ ⊢[PRAAx] lt j q) (hr : Γ ⊢[PRAAx] lt r (phi q)) :
    Γ ⊢[PRAAx] inst2 (TerminalVacuumZetaCoordinate.exactBody coeffBody) r
      (TerminalVacuumZetaCoordinate.data q i (address q j)) ≐
      qmul (cell (reduction q) r j) (traceProduct q i r) :=
  (arithmetic_weight (i := i) hq hj hr).eqTrans (qmul_congr (.eqRefl _) (arithmetic_at r hq hi))

theorem full_row (hq : Γ ⊢[PRAAx] le one q) (hi : Γ ⊢[PRAAx] lt i q) :
    Γ ⊢[PRAAx] arithmeticRow (full q) q i := by
  unfold arithmeticRow
  ipra_enter [hr] with [hq,hi] using [subst_full,phi]
  exact (full_at hq hi (in_period hq hr)).eqTrans (arithmetic_at _ hq (le_of_lt hi)).eqSymm

theorem reconstruct (hq : Γ ⊢[PRAAx] le one q)
    (hi : Γ ⊢[PRAAx] lt i q) (hj : Γ ⊢[PRAAx] lt j q) :
    Γ ⊢[PRAAx] cell (rightMap (full q) (reduction q) q (phi q) q) i j ≐ traceProduct q i j :=
  (row_numerator hq hi hj (full_row hq hi)).eqTrans (numerator_at j hq (le_of_lt hi))

#print axioms core_shape
#print axioms full_row
#print axioms reconstruct

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadNeighborTraceReduction
