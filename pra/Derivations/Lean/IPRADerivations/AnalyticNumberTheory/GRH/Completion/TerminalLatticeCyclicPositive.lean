import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalLatticeCyclicExtension

/-! For an integral source companion it is enough to test the
first m generator powers and strictly positive product exponents.
The omitted row is integral even without an equation for W. -/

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
open TerminalLatticeJoint (integral_power integral_trace localTrace subst_localTrace word)
open TerminalLatticeBlocks (integral_lift subst_ascending)
open TerminalIndexedCompanion (integral_companion)
open TerminalLatticePolynomial (power_zero)
open SpreadCodedPAdicIntegrality (matIntegral_matId)
open TerminalLatticeSource (integers subst_integers ascending_integer)
open private integral_of_den_one from IPRADerivations.Analysis.LinearAlgebra.Determinants.RationalDeterminantPrimeIntegral

variable {n : ℕ} {Γ : List (Fm PTm n)}

def positive (p A W m L : PTm n) :=
  Fm.all (le (var 0) (Syn.shift L) ⟶ le one (var 0) ⟶
    localLine (Syn.shift p) (Syn.shift A) (Syn.shift W) (Syn.shift m) (Syn.shift m) (var 0))
ipra_subst positive [Syn.subst_shift,Syn.shift_subst]

theorem base_line (p A W m : PTm n) (hp : Γ ⊢[PRAAx] prime p)
    (h : Γ ⊢[PRAAx] matIntegral p A m m) :
    Γ ⊢[PRAAx] localLine p A W m m zero := by
  unfold localLine mixed word
  ipra_enter [_hi] with [hp,h] using [Fermat.subst_prime,subst_matIntegral,subst_power,subst_rightMap]
  ipra_rw [power_zero] using [subst_qIntegral,SpreadMatrixTrace.subst_tr,subst_rightMap]
  exact integral_trace _ _ _ hp (matIntegral_rightMap hp (integral_power _ _ _ _ hp h)
    (matIntegral_matId _ _ hp))

theorem restore (p A W m L : PTm n) (hp : Γ ⊢[PRAAx] prime p)
    (h : Γ ⊢[PRAAx] matIntegral p A m m) (t : Γ ⊢[PRAAx] positive p A W m L) :
    Γ ⊢[PRAAx] localTrace p A W m m (succ L) := by
  unfold localTrace
  ipra_enter [hj] with [hp,h,t] using [Fermat.subst_prime,subst_matIntegral,subst_positive]
  ipra_scope j sh Δ
  ipra_cases (zero_or_succ j) as [hz,hs] with [hj,hp,h,t]
  · ipra_rw [hz] using [subst_localLine]
    exact base_line _ _ _ _ hp h
  · have u := Common.le_of_lt_succ hj
    have v := le_congr (.eqRefl _) hs.eqSymm (Common.one_le_succ _)
    ipra_elim t at j with [u,v] using [positive,subst_localLine]

theorem complete (p F W m L d : PTm n) (hp : Γ ⊢[PRAAx] prime p)
    (hm : Γ ⊢[PRAAx] le one m) (h : Γ ⊢[PRAAx] integers F m)
    (t : Γ ⊢[PRAAx] positive p (op (ascending F m) m) W m L) :
    Γ ⊢[PRAAx] localTrace p (op (ascending F m) m) W m d (succ L) := by
  have q : Γ ⊢[PRAAx] TerminalLocalCoefficient.coefficients p (ascending F m) m := by
    unfold TerminalLocalCoefficient.coefficients
    ipra_enter [hi] with [hp,h] using [Fermat.subst_prime,subst_integers,subst_ascending]
    exact integral_of_den_one _ _ hp (ascending_integer _ _ _ h hi)
  have a := integral_lift _ _ _ hp (integral_companion _ _ _ hp q)
  exact widen _ _ _ _ _ _ _ _ hp hm hm (companion_power _ _ hm) q (restore _ _ _ _ _ hp a t)

#print axioms base_line
#print axioms restore
#print axioms complete

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalLatticeCyclic
