import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalLatticeCyclicFunctional

/-! Read an arbitrary later trace from the first m using the
first column of an integral companion power. The second matrix
need not commute with the generator. -/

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
open TerminalLatticeJoint (lift_walk integral_power localTrace subst_localTrace)
open TerminalLatticeKrylov (col_integral)
open TerminalLatticeBlocks (integral_lift)
open TerminalIndexedCompanion (integral_companion)
open TerminalLocalCoefficient (subst_coefficients)
open SpreadCodedPAdicIntegrality (qIntegral)

variable {n : ℕ} {Γ : List (Fm PTm n)}

theorem coordinates (A P s m i : PTm n) (hs : Γ ⊢[PRAAx] le one s)
    (hm : Γ ⊢[PRAAx] le one m) (h : Γ ⊢[PRAAx] relation A P s m) :
    Γ ⊢[PRAAx] same (rightMap (inputs A s m) (col (power (op P m) m i) m zero) (s*s) m one)
      (vector (power A s i) s) (s*s) one := by
  have t := first_column A A (companion P m) s m i hs hm (power_map _ _ _ _ hs h)
  exact chain (pre _ _ (slice_same (flip (lift_walk _ _ _)) hm))
    (chain (flip (col_product _ _ _ _ _ _ hm)) t)

theorem extension (p A W P s m i j : PTm n) (hp : Γ ⊢[PRAAx] prime p)
    (hs : Γ ⊢[PRAAx] le one s) (hm : Γ ⊢[PRAAx] le one m)
    (h : Γ ⊢[PRAAx] relation A P s m)
    (q : Γ ⊢[PRAAx] TerminalLocalCoefficient.coefficients p P m) (b : Γ ⊢[PRAAx] localLine p A W s m j) :
    Γ ⊢[PRAAx] qIntegral p (mixed A W s i j) := by
  have k := integral_lift _ _ _ hp (integral_companion _ _ _ hp q)
  have v := col_integral (integral_power _ _ _ i hp k) hm
  have z := matIntegral_rightMap hp (integral_readings _ _ _ _ _ _ hs b) v
  have a := chain (assoc (functional W s j) (inputs A s m) (col (power (op P m) m i) m zero)
    one (s*s) m one) (pre _ _ (coordinates _ _ _ _ _ hs hm h))
  exact qDivisible_congr _ _ ((read a (le_refl one) (le_refl one)).eqTrans (on_power _ _ _ _ _ hs))
    (matDivisible_at z (le_refl one) (le_refl one))

theorem widen (p A W P s m b d : PTm n) (hp : Γ ⊢[PRAAx] prime p)
    (hs : Γ ⊢[PRAAx] le one s) (hm : Γ ⊢[PRAAx] le one m)
    (h : Γ ⊢[PRAAx] relation A P s m) (q : Γ ⊢[PRAAx] TerminalLocalCoefficient.coefficients p P m)
    (t : Γ ⊢[PRAAx] localTrace p A W s m b) :
    Γ ⊢[PRAAx] localTrace p A W s d b := by
  unfold localTrace localLine
  ipra_enter [hj,_hi] with [hp,hs,hm,h,q,t] using [Fermat.subst_prime,subst_relation,
    subst_coefficients,subst_localTrace]
  ipra_scope [j,i] sh Δ
  ipra_specialize t at j as r with [hj] using [localTrace,subst_localLine]
  exact extension _ _ _ _ _ _ _ _ hp hs hm h q r

#print axioms coordinates
#print axioms extension
#print axioms widen

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalLatticeCyclic
