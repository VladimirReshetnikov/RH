import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalLatticeJointInitial

/-! The companion in ascending coordinates sends a standard basis
column to its successor, except at the last column where it reads
the supplied coefficient list. Work with embedded rational codes
so that the list need not be in normal form. -/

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

variable {n : ℕ} {Γ : List (Fm PTm n)}

def op (P m : PTm n) := lift (companion P m) m
def basis (m j : PTm n) := col (matId m) m j
def entries (P m : PTm n) := lift (rows P m) m
ipra_subst op
ipra_subst basis
ipra_subst entries

theorem apply_basis (A m j : PTm n) (hj : Γ ⊢[PRAAx] lt j m)
    (h : Γ ⊢[PRAAx] canonicalCells A m m) :
    Γ ⊢[PRAAx] same (rightMap A (basis m j) m m one) (col A m j) m one :=
  chain (flip (col_product _ _ _ _ _ _ hj)) (slice_same (rightMap_id_right _ _ _ h) hj)

theorem compare_columns {A B m j k : PTm n} (h : Γ ⊢[PRAAx] TerminalIndexedColumn.equal A B m j k) :
    Γ ⊢[PRAAx] same (col A m j) (col B m k) m one := by
  unfold same row
  ipra_enter [hi,ht] with [h] using [TerminalIndexedColumn.subst_equal,subst_col]
  exact (col_at _ _ _ _ _ hi ht).eqTrans
    ((TerminalIndexedColumn.get h hi).eqTrans (col_at _ _ _ _ _ hi ht).eqSymm)

theorem successor (P m j : PTm n) (h : Γ ⊢[PRAAx] lt (succ j) m) :
    Γ ⊢[PRAAx] same (rightMap (op P m) (basis m j) m m one) (basis m (succ j)) m one := by
  have hj := le_trans (le_succ_self _) h
  exact chain (apply_basis _ _ _ hj (lift_canonical _ _))
    (chain (compare_columns (next_column P m j hj h)) (slice_same (lift_unit _) h))

theorem final_column (P m j : PTm n) (hj : Γ ⊢[PRAAx] lt j m) (h : Γ ⊢[PRAAx] succ j ≐ m) :
    Γ ⊢[PRAAx] same (rightMap (op P m) (basis m j) m m one) (col (entries P m) m zero) m one :=
  chain (apply_basis _ _ _ hj (lift_canonical _ _)) (compare_columns (last_column P m j hj h))

#print axioms apply_basis
#print axioms compare_columns
#print axioms successor
#print axioms final_column

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalLatticeCyclic
