import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalLatticeCyclicOrbit

/-! An operator commuting with the companion is determined by
its action on the first column. Apply this principle to compare
the two sides of a polynomial equation. -/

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

theorem propagate (P A m j : PTm n) (hj : Γ ⊢[PRAAx] lt (succ j) m)
    (h : Γ ⊢[PRAAx] central (op P m) A m) :
    Γ ⊢[PRAAx] same (rightMap A (basis m (succ j)) m m one)
      (rightMap (op P m) (rightMap A (basis m j) m m one) m m one) m one :=
  chain (pre _ _ (flip (successor _ _ _ hj))) (chain (flip (assoc _ _ _ _ _ _ _))
    (chain (post _ _ (flip h)) (assoc _ _ _ _ _ _ _)))

theorem from_first (P A B m j : PTm n) (hj : Γ ⊢[PRAAx] lt j m)
    (ha : Γ ⊢[PRAAx] central (op P m) A m) (hb : Γ ⊢[PRAAx] central (op P m) B m)
    (e : Γ ⊢[PRAAx] same (rightMap A (basis m zero) m m one)
      (rightMap B (basis m zero) m m one) m one) :
    Γ ⊢[PRAAx] same (rightMap A (basis m j) m m one) (rightMap B (basis m j) m m one) m one := by
  ipra_binduct_upto j using [subst_same,subst_basis,subst_rightMap]
  · exact e
  · ipra_step [ih,hk] with [hj,ha,hb] using [subst_same,subst_basis,subst_rightMap,subst_central,subst_op]
    have h := le_trans (Order.succ_le_succ hk) hj
    exact chain (propagate _ _ _ _ h ha) (chain (pre _ _ ih) (flip (propagate _ _ _ _ h hb)))

theorem determined (P A B m : PTm n)
    (ha : Γ ⊢[PRAAx] central (op P m) A m) (hb : Γ ⊢[PRAAx] central (op P m) B m)
    (a : Γ ⊢[PRAAx] canonicalCells A m m) (b : Γ ⊢[PRAAx] canonicalCells B m m)
    (e : Γ ⊢[PRAAx] same (rightMap A (basis m zero) m m one)
      (rightMap B (basis m zero) m m one) m one) :
    Γ ⊢[PRAAx] same A B m m := by
  unfold same row
  ipra_enter [hi,hj] with [ha,hb,a,b,e] using [subst_central,subst_op,subst_canonicalCells,
    subst_same,subst_rightMap,subst_basis]
  have c := chain (flip (apply_basis _ _ _ hj a)) (chain (from_first _ _ _ _ _ hj ha hb e) (apply_basis _ _ _ hj b))
  exact (col_at _ _ _ _ _ hi (le_refl one)).eqSymm.eqTrans
    ((read c hi (le_refl one)).eqTrans (col_at _ _ _ _ _ hi (le_refl one)))

#print axioms propagate
#print axioms from_first
#print axioms determined

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalLatticeCyclic
