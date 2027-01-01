import IPRADerivations.Analysis.LinearAlgebra.Fillings.GaussianFillingTailCycle

/-! # The cyclic shift on selectors containing zero

The first row and column give a unit determinant factor. The rest
of the minor is the same cyclic pattern as on the tail selectors. -/

set_option autoImplicit false
set_option maxHeartbeats 680000

namespace LeanProofs.IPRA.Analysis.GaussianFillingBranch

open_ipra
open LeanProofs.IPRA.AnalyticNumberTheory.GRH
open GaussianCycleDeterminant (cycle cycleRow subst_cycleRow determinant)
open GaussianInitialSelectors (initialRows initial_at subst_initialRows)
open GaussianPolynomialDeterminantTerms (cell subst_cell one_mul_canonical)
open GaussianRationalFiberVandermonde (subst_delta)
open GaussianRationalHorner (qzero subst_qzero)
open GaussianRationalSyntheticDivision (qone qone_canonical qzero_canonical qmul_congr)
open GaussianScalarColumnSelection (cell_congr)
open GaussianScalarDeterminant (scalarDet scalar_det_canonical)
open GaussianScalarDeterminantLaplace (unitSign)
open GaussianTailCycle (matrix pivot top_zero last_zero)
open GaussianTranslatedNonconstant (recode recode_eq recode_congr)
open TerminalFillingMinorAction (minor_at)
open TerminalFirstBlockDeterminant (scalar_det_first_block zeroAfterFirstColumn tailTable
  tail_lookup subst_tailTable)

variable {n : ℕ} {Γ : List (Fm PTm n)} {h m j : PTm n}

def rotatedInitial (h m : PTm n) :=
  rotated (initialRows (succ h)) (initialRows h) h m

ipra_subst rotatedInitial [subst_rotated,subst_initialRows]

private theorem first_cell (m : PTm n) (hj : Γ ⊢[PRAAx] lt j h) :
    Γ ⊢[PRAAx] cell (rotatedInitial h m) zero j ≐ recode (cell (matrix m) zero j) := by
  have row := initial_at _ _ (Common.one_le_succ h (Γ := Γ))
  have col := (selector_prefix (initialRows h) m (le_succ_self h) hj).eqTrans (initial_at _ _ hj)
  exact ipra_chain [minor_at _ _ _ _ _ _ _ (Common.one_le_succ h)
    (lt_of_lt_of_le hj (le_succ_self h)) (lt_congr row.eqSymm (.eqRefl _) (Common.one_le_succ m)),
    recode_congr (cell_congr (.eqRefl _) row col)]

private theorem first_last (fit : Γ ⊢[PRAAx] le (succ h) m) :
    Γ ⊢[PRAAx] cell (rotatedInitial h m) zero h ≐ qzero := by
  have row := initial_at _ _ (Common.one_le_succ h (Γ := Γ))
  have col := selector_last (initialRows h) m (le_refl (succ h) (Γ := Γ))
  have final := last_zero (le_trans (Common.one_le_succ h) fit)
    (Common.one_le_succ m) (Order.ne_symm (PRA.succNeZero zero))
  exact ipra_chain [minor_at _ _ _ _ _ _ _ (Common.one_le_succ h) (le_refl _)
    (lt_congr row.eqSymm (.eqRefl _) (Common.one_le_succ m)),
    recode_congr ((cell_congr (.eqRefl _) row col).eqTrans final),recode_eq _ qzero_canonical]

private theorem first_zero (fit : Γ ⊢[PRAAx] le (succ h) m) (hj : Γ ⊢[PRAAx] lt j h) :
    Γ ⊢[PRAAx] cell (rotatedInitial h m) zero (succ j) ≐ qzero := by
  ipra_cases lt_or_eq_of_le (a := succ j) (b := h) hj as [before,last] with [fit,hj]
  · exact ipra_chain [first_cell _ before,recode_congr (top_zero
      (lt_of_lt_of_le hj (le_trans (le_succ_self _) fit))),recode_eq _ qzero_canonical]
  · ipra_rw [last] using [subst_cell]
    exact first_last fit

theorem initial_cycle (fit : Γ ⊢[PRAAx] le (succ (succ h)) m) :
    Γ ⊢[PRAAx] cycle (tailTable (rotatedInitial (succ h) m) (succ h)) h := by
  unfold cycle
  ipra_enter [hi] with [fit] using [subst_cell,subst_delta,subst_rotatedInitial,
    subst_cycleRow,subst_tailTable]
  refine .andI ?_ ?_
  · have a := Order.succ_le_succ hi
    have size := le_trans (le_succ_self _) fit
    exact ipra_chain [tail_lookup _ _ _ _ hi (le_refl _),
      rotated_last _ a (initial_at _ _ a) (lt_of_lt_of_le hi size)]
  · ipra_enter [hj] with [hi,fit] using [cycleRow,subst_cell,subst_delta,
      subst_rotatedInitial,subst_tailTable]
    have a := Order.succ_le_succ hi
    have b := Order.succ_le_succ hj
    have size := le_trans (le_succ_self _) fit
    exact ipra_chain [tail_lookup _ _ _ _ hi (lt_of_lt_of_le hj (le_succ_self _)),
      rotated_step a b (initial_at _ _ a) (initial_at _ _ b)
        (lt_of_lt_of_le hi size) (lt_of_lt_of_le b size)]

theorem rotated_initial_det (fit : Γ ⊢[PRAAx] le (succ (succ h)) m) :
    Γ ⊢[PRAAx] scalarDet (rotatedInitial (succ h) m) (succ (succ h)) ≐ unitSign h := by
  have off : Γ ⊢[PRAAx] zeroAfterFirstColumn (rotatedInitial (succ h) m) (succ h) zero := by
    ipra_enter [hj] with [fit] using [zeroAfterFirstColumn,subst_rotatedInitial,subst_cell,subst_qzero]
    exact first_zero fit hj
  have first := (first_cell m (Common.one_le_succ h (Γ := Γ))).eqTrans
    ((recode_congr (pivot m)).eqTrans (recode_eq _ qone_canonical))
  exact ipra_chain [scalar_det_first_block _ _ off,qmul_congr first (.eqRefl _),
    one_mul_canonical _ (scalar_det_canonical _ _),determinant (initial_cycle fit)]

#print axioms subst_rotatedInitial
#print axioms initial_cycle
#print axioms rotated_initial_det

end LeanProofs.IPRA.Analysis.GaussianFillingBranch
