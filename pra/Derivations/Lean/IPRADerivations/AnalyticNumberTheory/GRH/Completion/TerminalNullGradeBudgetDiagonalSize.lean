import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullGradeBudgetRowFlags
import IPRADerivations.Foundations.HistogramSupport
import IPRADerivations.Foundations.KroneckerSubstitution

/-! # Number of active rows of a coded diagonal

Count each in-range index once, regardless of its multiplicity in the
code. The count vanishes at the absent label. For a list of distinct
indices in range it is exactly the length of the list. -/

set_option autoImplicit false
set_option maxHeartbeats 850000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.GradeBudget

open_ipra
open LeanProofs.IPRA.Foundations.NaturalHistogram (support_sum)
open LeanProofs.IPRA.Pigeonhole (noRep)
open TerminalFillingKronecker (labelRange)
open TerminalNullChoice (marked subst_marked)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def activeRow : PTm 2 := marked (rowFlag (var 1) (var 0))
def diagonalSize : PTm 2 := ap2 (sumF activeRow) (var 1) (var 0)

theorem active_row_at (z i : PTm n) :
    Γ ⊢[PRAAx] inst2 activeRow i z ≐ marked (rowFlag z i) := by
  ipra_eval [activeRow,subst_marked,subst_rowFlag]

theorem diagonal_size_at (z r : PTm n) :
    Γ ⊢[PRAAx] inst2 diagonalSize z r ≐ ap2 (sumF activeRow) r z := by
  ipra_eval [diagonalSize]

theorem diagonal_zero (r : PTm n) :
    Γ ⊢[PRAAx] inst2 diagonalSize zero r ≐ zero := by
  refine (diagonal_size_at _ _).eqTrans ?_
  ipra_sum_zero [_hi]
  refine (active_row_at _ _).eqTrans ?_
  exact Common.eqb_compl_zero_of_eq (row_absent _)

theorem diagonal_code {J k r : PTm n} (fit : Γ ⊢[PRAAx] labelRange J k r)
    (distinct : Γ ⊢[PRAAx] noRep weightBody k J) :
    Γ ⊢[PRAAx] inst2 diagonalSize (rowCode J k) r ≐ k := by
  refine (diagonal_size_at _ _).eqTrans
    (support_sum weightBody activeRow r k J (rowCode J k) ?_ distinct ?_)
  · ipra_enter [hi]
    rw [weight_at]
    exact fit.allOpen.wk.impE hi
  · ipra_enter [_hi] using [subst_rowCode]
    exact (active_row_at _ _).eqTrans
      (congrMonus (.eqRefl _) (Common.congrEqb (row_present _ _ _) (.eqRefl _)))

#print axioms active_row_at
#print axioms diagonal_size_at
#print axioms diagonal_zero
#print axioms diagonal_code

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.GradeBudget
