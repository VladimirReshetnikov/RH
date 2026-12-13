import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalLatticeCyclicShift

/-! For fixed W and j, the linear functional B ↦ tr(B W^j)
on vectorized matrices reads the initial mixed traces on the
columns of the first m powers of A. -/

set_option autoImplicit false
set_option maxHeartbeats 410000
set_option maxRecDepth 7100

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalLatticeCyclic

open_ipra exports
open LeanProofs.IPRA.Analysis
open GaussianPolynomialDeterminantTerms (cell subst_cell)
open GaussianRationalFiberVandermonde (table table_lookup)
open GaussianRationalRightMapRank (rightMap right_map_cell subst_rightMap)
open Primes (prime)
open SpreadCodedPAdicIntegrality (matIntegral matDivisible matDivisibleRow matDivisible_at
  matIntegral_rightMap subst_matIntegral subst_matDivisible qDivisible qDivisible_congr)
open SpreadMatrixTrace (same row read chain flip pre post assoc subst_same)
open TerminalIndexedMatrix (lift subst_lift)
open TerminalIndexedCompanion (companion unit next_column last_column subst_companion subst_unit)
open TerminalLatticeBlocks (slice_same)
open TerminalLatticeKrylov (col col_at col_product subst_col columns subst_columns column_at
  reversed subst_reversed orbit subst_orbit orbit_zero orbit_succ)
open TerminalCrossScalar (rows subst_rows)
open SpreadCodedMatrixAlgebra (matId subst_matId canonicalCells subst_canonicalCells
  rightMap_id_right rightMap_id_left same_refl)
open TerminalLatticeApprox (lift_canonical)
open TerminalLatticeJoint (lift_unit)
open TerminalLatticePolynomial (central subst_central power power_canonical power_central power_on
  polynomial polynomial_on polynomial_canonical polynomial_central annihilator)
open TerminalLatticeKrylov (transition down reverse_product)
open TerminalLatticeBlocks (ascending coefficient_column)
open TerminalLatticePolynomial (mapped subst_mapped subst_power)
open TerminalLatticeBlocks (repeatMatrix subst_repeatMatrix seed subst_seed full_orbit vector subst_vector)
open TerminalLatticeKrylov (col_orbit)
open TerminalLatticeJoint (inputs subst_inputs first_column)
open TerminalLatticeBlocks (diagonalRow subst_diagonalRow vector_product trace_vector)
open TerminalLatticeJoint (mixed subst_mixed localLine subst_localLine)
open SpreadMatrixTrace (cyclic)
open SpreadCodedMatrixAlgebra (rightMap_canonical)
open SpreadCodedPAdicIntegrality (subst_qIntegral)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def functional (W s j : PTm n) :=
  rightMap (diagonalRow s) (repeatMatrix (power W s j) s) one (s*s) (s*s)
def readings (A W s m j : PTm n) :=
  rightMap (functional W s j) (inputs A s m) one (s*s) m
ipra_subst functional
ipra_subst readings

theorem on_power (A W s i j : PTm n) (hs : Γ ⊢[PRAAx] le one s) :
    Γ ⊢[PRAAx] cell (rightMap (functional W s j) (vector (power A s i) s) one (s*s) one)
      zero zero ≐ mixed A W s i j := by
  have t := chain (assoc (diagonalRow s) (repeatMatrix (power W s j) s) (vector (power A s i) s)
    one (s*s) (s*s) one) (pre _ _ (vector_product _ _ _ hs))
  exact (read t (le_refl one) (le_refl one)).eqTrans
    ((trace_vector _ _ (rightMap_canonical _ _ _ _ _)).eqTrans (cyclic _ _ _ _))

theorem reading_at (A W s m j i : PTm n) (hs : Γ ⊢[PRAAx] le one s) (hi : Γ ⊢[PRAAx] lt i m) :
    Γ ⊢[PRAAx] cell (readings A W s m j) zero i ≐ mixed A W s i j := by
  have t := chain (col_product (functional W s j) (inputs A s m) one _ _ _ hi)
    (pre _ _ (chain (col_orbit _ _ _ _ _ hi) (full_orbit _ _ _ hs)))
  exact (col_at _ _ _ _ _ (le_refl one) (le_refl one)).eqSymm.eqTrans
    ((read t (le_refl one) (le_refl one)).eqTrans (on_power _ _ _ _ _ hs))

theorem integral_readings (p A W s m j : PTm n) (hs : Γ ⊢[PRAAx] le one s)
    (b : Γ ⊢[PRAAx] localLine p A W s m j) :
    Γ ⊢[PRAAx] matIntegral p (readings A W s m j) one m := by
  unfold matIntegral matDivisible matDivisibleRow
  ipra_enter [hz,hi] with [hs,b] using [subst_localLine,subst_readings]
  ipra_scope [z,i] sh Δ
  ipra_rw [TerminalLatticeKrylov.only_zero _ hz] using [subst_qIntegral,subst_cell]
  ipra_specialize b at i as v with [hi] using [localLine,subst_mixed,subst_qIntegral]
  exact qDivisible_congr _ _ (reading_at _ _ _ _ _ _ hs hi).eqSymm v

#print axioms on_power
#print axioms reading_at
#print axioms integral_readings

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalLatticeCyclic
