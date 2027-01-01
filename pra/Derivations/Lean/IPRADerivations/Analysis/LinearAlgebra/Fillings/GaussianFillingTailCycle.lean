import IPRADerivations.Analysis.LinearAlgebra.Determinants.SpecialMatrices.GaussianCycleDeterminant
import IPRADerivations.Analysis.LinearAlgebra.Fillings.GaussianFillingDroppedMinor
import IPRADerivations.Analysis.LinearAlgebra.Matrices.GaussianTailCycle

/-! # Rotating an appended row into the first positive position

The permutation fixes zero and takes the last row to one. On the
selectors starting at one it induces a cyclic column shift. The
same entry formulas apply after deleting a fixed first row
and first column from a minor on the initial selectors. -/

set_option autoImplicit false
set_option maxHeartbeats 660000

namespace LeanProofs.IPRA.Analysis.GaussianFillingBranch

open_ipra
open LeanProofs.IPRA.AnalyticNumberTheory.GRH
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry)
open GaussianCycleDeterminant (cycle cycleRow determinant)
open GaussianPolynomialDeterminantTerms (cell subst_cell)
open GaussianRationalFiberVandermonde (delta subst_delta delta_canonical)
open GaussianScalarColumnSelection (cell_congr)
open GaussianScalarDeterminant (scalarDet)
open GaussianScalarDeterminantLaplace (unitSign)
open GaussianTailCycle (matrix subst_matrix lookup rowOf_last delta_succ step)
open GaussianTranslatedNonconstant (recode recode_eq recode_congr)
open GaussianVandermondeCompletionElimination (delta_congr)
open TerminalFillingMinorAction (minorTable subst_minorTable minor_at)

variable {n : ℕ} {Γ : List (Fm PTm n)} {P Q m h i j a b : PTm n}

def rotated (P Q h m : PTm n) :=
  minorTable (matrix m) P (selector Q h (succ h) m) (succ m) (succ h)

ipra_subst rotated [subst_minorTable,subst_matrix,subst_selector]

theorem rotated_last (Q : PTm n) (hi : Γ ⊢[PRAAx] lt i (succ h))
    (row : Γ ⊢[PRAAx] entry P i ≐ succ a) (ha : Γ ⊢[PRAAx] lt a m) :
    Γ ⊢[PRAAx] cell (rotated P Q h m) i h ≐ delta a zero := by
  have r := lt_congr row.eqSymm (.eqRefl _) (Order.succ_le_succ ha)
  refine (minor_at _ _ _ _ _ _ _ hi (le_refl _) r).eqTrans ?_
  refine (recode_congr ?_).eqTrans (recode_eq _ (delta_canonical _ _))
  exact ipra_chain [cell_congr (.eqRefl _) row (selector_last Q m (le_refl (succ h))),
    lookup (Order.succ_le_succ ha) (le_refl _),
    delta_congr (.eqRefl _) (rowOf_last (le_trans (Common.one_le_succ a) ha)),delta_succ _ zero]

theorem rotated_step (hi : Γ ⊢[PRAAx] lt i (succ h)) (hj : Γ ⊢[PRAAx] lt j h)
    (row : Γ ⊢[PRAAx] entry P i ≐ succ a) (col : Γ ⊢[PRAAx] entry Q j ≐ succ b)
    (ha : Γ ⊢[PRAAx] lt a m) (hb : Γ ⊢[PRAAx] lt (succ b) m) :
    Γ ⊢[PRAAx] cell (rotated P Q h m) i j ≐ delta a (succ b) := by
  have r := lt_congr row.eqSymm (.eqRefl _) (Order.succ_le_succ ha)
  have c := (selector_prefix Q m (le_succ_self h) hj).eqTrans col
  refine (minor_at _ _ _ _ _ _ _ hi (lt_of_lt_of_le hj (le_succ_self _)) r).eqTrans ?_
  exact (recode_congr ((cell_congr (.eqRefl _) row c).eqTrans (step ha hb))).eqTrans
    (recode_eq _ (delta_canonical _ _))

theorem tail_cycle (fit : Γ ⊢[PRAAx] le (succ h) m) :
    Γ ⊢[PRAAx] cycle (rotated (tailSelectors (succ h)) (tailSelectors h) h m) h := by
  unfold cycle
  ipra_enter [hi] with [fit] using [subst_cell,subst_delta,subst_rotated,subst_tailSelectors,
    GaussianCycleDeterminant.subst_cycleRow]
  refine .andI (rotated_last _ hi (tail_at hi) (lt_of_lt_of_le hi fit)) ?_
  ipra_enter [hj] with [fit,hi] using [cycleRow,subst_cell,subst_delta,subst_rotated,subst_tailSelectors]
  exact rotated_step hi hj (tail_at hi) (tail_at hj)
    (lt_of_lt_of_le hi fit) (lt_of_lt_of_le (Order.succ_le_succ hj) fit)

theorem rotated_tail_det (fit : Γ ⊢[PRAAx] le (succ h) m) :
    Γ ⊢[PRAAx] scalarDet (rotated (tailSelectors (succ h)) (tailSelectors h) h m) (succ h) ≐
      unitSign h := determinant (tail_cycle fit)

#print axioms subst_rotated
#print axioms rotated_last
#print axioms rotated_step
#print axioms tail_cycle
#print axioms rotated_tail_det

end LeanProofs.IPRA.Analysis.GaussianFillingBranch
