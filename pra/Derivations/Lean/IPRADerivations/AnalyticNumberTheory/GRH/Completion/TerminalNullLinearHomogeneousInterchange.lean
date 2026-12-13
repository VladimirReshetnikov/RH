import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullLinearHomogeneousGrid

/-! Factor the fixed power from each row or column. Gaussian Fubini
then exchanges the two axes without any coefficient hypothesis. -/

set_option autoImplicit false
set_option maxHeartbeats 1070000
set_option maxRecDepth 7000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.MinorSubst

open_ipra
open LeanProofs.IPRA.Analysis
open GaussianRationalHorner (qmul subst_qmul)
open GaussianRationalSyntheticDivision (qmul_congr)
open GaussianRationalReciprocal (power subst_power)
open GaussianRationalFubini (row_entry column_entry row_sum_at column_sum_at)
open GaussianRationalFiniteSum (sum_multiply multiply_body_at)
open GaussianRationalPowerAlgebra (qmul_commutative commute_nested)

variable {n : ℕ} {Γ : List (Fm PTm n)}

theorem power_grid_row (f : PTm 3) (B x y z i : PTm n) :
    Γ ⊢[PRAAx] GaussianRationalFubini.row (powerGrid f) i B (pairT x (pairT y z)) ≐
      qmul (power y i) (seriesValue (GaussianRationalFubini.rowBody f) B (pairT i x) z) := by
  refine Prf.eqTrans ?_ (sum_multiply _ _ _ _)
  refine GaussianRationalFiniteSum.sum_congr_bounded _ _ _ _ _ ?_
  ipra_enter [_hj] using [subst_pairT,subst_power]
  rw [← GaussianRationalFubini.row_body_at]
  refine (row_entry _ _ _ _).eqTrans ((power_grid_at _ _ _ _ _ _).eqTrans ?_)
  refine Prf.eqTrans ?_ (multiply_body_at _ _ _ _).eqSymm
  exact qmul_congr (.eqRefl _) ((qmul_congr (row_entry _ _ _ _).eqSymm (.eqRefl _)).eqTrans
    (series_entry_at _ _ _ _).eqSymm)

theorem power_grid_column (f : PTm 3) (A x y z j : PTm n) :
    Γ ⊢[PRAAx] GaussianRationalFubini.column (powerGrid f) j A (pairT x (pairT y z)) ≐
      qmul (power z j) (seriesValue (GaussianRationalFubini.columnBody f) A (pairT j x) y) := by
  refine Prf.eqTrans ?_ (sum_multiply _ _ _ _)
  refine GaussianRationalFiniteSum.sum_congr_bounded _ _ _ _ _ ?_
  ipra_enter [_hi] using [subst_pairT,subst_power]
  rw [← GaussianRationalFubini.column_body_at]
  refine (column_entry _ _ _ _).eqTrans ((power_grid_at _ _ _ _ _ _).eqTrans ?_)
  refine Prf.eqTrans ?_ (multiply_body_at _ _ _ _).eqSymm
  refine (qmul_congr (.eqRefl _) (qmul_commutative _ _)).eqTrans ((commute_nested _ _ _).eqTrans ?_)
  exact qmul_congr (.eqRefl _) ((qmul_commutative _ _).eqTrans
    ((qmul_congr (column_entry _ _ _ _).eqSymm (.eqRefl _)).eqTrans (series_entry_at _ _ _ _).eqSymm))

theorem iterated_rows (f : PTm 3) (A B x y z : PTm n) :
    Γ ⊢[PRAAx] iterated (GaussianRationalFubini.rowBody f) A B x y z ≐
      GaussianRationalFubini.rowFirst (powerGrid f) A B (pairT x (pairT y z)) := by
  refine GaussianRationalFiniteSum.sum_congr_bounded _ _ _ _ _ ?_
  ipra_enter [_hi] using [subst_pairT]
  refine (axis_term_at _ _ _ _ _ _).eqTrans ?_
  rw [← GaussianRationalFubini.row_sum_body_at]
  exact ((row_sum_at _ _ _ _).eqTrans (power_grid_row _ _ _ _ _ _)).eqSymm

theorem iterated_columns (f : PTm 3) (A B x y z : PTm n) :
    Γ ⊢[PRAAx] iterated (GaussianRationalFubini.columnBody f) B A x z y ≐
      GaussianRationalFubini.columnFirst (powerGrid f) A B (pairT x (pairT y z)) := by
  refine GaussianRationalFiniteSum.sum_congr_bounded _ _ _ _ _ ?_
  ipra_enter [_hj] using [subst_pairT]
  refine (axis_term_at _ _ _ _ _ _).eqTrans ?_
  rw [← GaussianRationalFubini.column_sum_body_at]
  exact ((column_sum_at _ _ _ _).eqTrans (power_grid_column _ _ _ _ _ _)).eqSymm

theorem iterated_interchange (f : PTm 3) (A B x y z : PTm n) :
    Γ ⊢[PRAAx] iterated (GaussianRationalFubini.rowBody f) A B x y z ≐
      iterated (GaussianRationalFubini.columnBody f) B A x z y :=
  (iterated_rows _ _ _ _ _ _).eqTrans
    ((GaussianRationalFubini.fubini _ _ _ _).eqTrans (iterated_columns _ _ _ _ _ _).eqSymm)

#print axioms power_grid_row
#print axioms power_grid_column
#print axioms iterated_rows
#print axioms iterated_columns
#print axioms iterated_interchange

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.MinorSubst
