import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalLatticeCyclicCentral

/-! The m-th power of the companion is the combination of its
lower powers specified by its final column. Reverse the coefficients
once to match polynomial evaluation and then specialize to the
negative coefficients of a monic polynomial. -/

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

variable {n : ℕ} {Γ : List (Fm PTm n)}

def coefficients (P m : PTm n) := col (down (entries P m) m) m zero
ipra_subst coefficients [TerminalLatticeKrylov.subst_down]

theorem evaluate (P B m : PTm n) (hm : Γ ⊢[PRAAx] le one m)
    (e : Γ ⊢[PRAAx] same (coefficients P m) B m one) :
    Γ ⊢[PRAAx] same (polynomial (op P m) B m m) (power (op P m) m m) m m := by
  let A := op P m
  let b := basis m zero
  have r := chain (slice_same (flip (reverse_product (columns A b m m) (entries P m) m m)) hm)
    (chain (slice_same (post (entries P m) m (full_basis P m)) hm) (col_product _ _ _ _ _ _ hm))
  have a := chain (polynomial_on A b B m m) (chain (pre _ _ (flip e))
    (chain (flip (col_product _ _ _ _ _ _ hm)) r))
  have t := chain (power_on A b m m) (pre _ _ (last_orbit _ _ hm))
  exact determined P _ _ m (polynomial_central _ _ _ _) (power_central _ _ _)
    (polynomial_canonical _ _ _ _) (power_canonical _ _ _) (chain a (flip t))

theorem companion_power (P m : PTm n) (hm : Γ ⊢[PRAAx] le one m) :
    Γ ⊢[PRAAx] same (polynomial (op P m) (coefficients P m) m m) (power (op P m) m m) m m :=
  evaluate P _ m hm (same_refl _ _ _)

theorem annihilates (F m : PTm n) (hm : Γ ⊢[PRAAx] le one m) :
    Γ ⊢[PRAAx] annihilator (rows F m) (lift (companion (ascending F m) m) m) m m :=
  evaluate _ _ _ hm (coefficient_column _ _ hm)

#print axioms evaluate
#print axioms companion_power
#print axioms annihilates

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalLatticeCyclic
