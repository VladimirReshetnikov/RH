import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalLatticeCyclicBasis

/-! Starting on the first basis column recovers the identity
matrix over the first m steps. At the next step we read exactly
the input list of coefficients. -/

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

theorem unit_orbit (P m j : PTm n) (hj : Γ ⊢[PRAAx] lt j m) :
    Γ ⊢[PRAAx] same (orbit (op P m) (basis m zero) m j) (basis m j) m one := by
  ipra_binduct_upto j using [subst_same,subst_orbit,subst_basis]
  · ipra_rw [orbit_zero] using [subst_same]
    exact same_refl _ _ _
  · ipra_step [ih,hk] with [hj] using [subst_same,subst_orbit,subst_op,subst_basis]
    ipra_rw [orbit_succ] using [subst_same]
    exact chain (pre _ _ ih) (successor _ _ _ (le_trans (Order.succ_le_succ hk) hj))

theorem full_basis (P m : PTm n) :
    Γ ⊢[PRAAx] same (columns (op P m) (basis m zero) m m) (matId m) m m := by
  unfold same row
  ipra_enter [hi,hj] using [subst_columns,subst_op,subst_basis,subst_matId]
  exact (column_at _ _ _ _ _ _ hi hj).eqTrans
    ((read (unit_orbit _ _ _ hj) hi (le_refl one)).eqTrans (col_at _ _ _ _ _ hi (le_refl one)))

theorem last_orbit (P m : PTm n) (hm : Γ ⊢[PRAAx] le one m) :
    Γ ⊢[PRAAx] same (orbit (op P m) (basis m zero) m m) (col (entries P m) m zero) m one := by
  have hj := Common.pred_lt (Common.pos_of_one_le hm)
  have e := (Common.pos_of_one_le hm).eqSymm
  have r := chain (pre (op P m) m (unit_orbit P m _ hj)) (final_column _ _ _ hj e)
  ipra_rw [← orbit_succ,e] at r using [subst_same,subst_orbit]
  exact r

#print axioms unit_orbit
#print axioms full_basis
#print axioms last_orbit

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalLatticeCyclic
