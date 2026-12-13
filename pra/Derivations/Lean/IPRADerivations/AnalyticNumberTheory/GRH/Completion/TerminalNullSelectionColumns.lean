import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullFillingDirections

/-! Select global row labels in their stored order, keeping directions
on the row axis. Equal or repeated selectors require no exception. -/

set_option autoImplicit false
set_option maxHeartbeats 1500000
set_option maxRecDepth 7200

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame

open_ipra
open LeanProofs.IPRA.Analysis.GaussianPolynomialDeterminantTerms (cell subst_cell)
open LeanProofs.IPRA.Analysis.GaussianRationalFiberVandermonde (table subst_table table_lookup)
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry)
open SourceCoefficientReductionSemiFillingSplits
  (colouredFilling subst_colouredFilling coloured_column_at)
open SourceCoefficientReductionSemiMinor (colour_rows_at)

variable {n : ℕ} {Γ : List (Fm PTm n)}

private def directedCell : PTm 3 :=
  cell (fstT (var 2)) (var 0) (entry (sndT (var 2)) (var 1))

def directedSelection (U R h : PTm n) :=
  table directedCell h h (pairT U R)
ipra_subst directedSelection [subst_table]

def selectorRange (R h m : PTm n) :=
  Fm.all (lt (var 0) (Syn.shift h) ⟶ lt (entry (Syn.shift R) (var 0)) (Syn.shift m))
ipra_subst selectorRange [Syn.subst_shift,Syn.shift_subst]

theorem directed_selection_at (U R h i a : PTm n)
    (hi : Γ ⊢[PRAAx] lt i h) (ha : Γ ⊢[PRAAx] lt a h) :
    Γ ⊢[PRAAx] cell (directedSelection U R h) i a ≐ cell U i (entry R a) := by
  refine (table_lookup directedCell h h _ i a hi ha).eqTrans ?_
  ipra_eval [directedCell,subst_cell,subst_entry]

theorem selector_range_at (R h m a : PTm n)
    (hr : Γ ⊢[PRAAx] selectorRange R h m) (ha : Γ ⊢[PRAAx] lt a h) :
    Γ ⊢[PRAAx] lt (entry R a) m := by
  ipra_elim hr at a with [ha] using [selectorRange,subst_entry]

theorem coloured_selector_range (A R C K m d j : PTm n)
    (colour : Γ ⊢[PRAAx] colouredFilling A R C K m d) (hj : Γ ⊢[PRAAx] lt j d) :
    Γ ⊢[PRAAx] selectorRange (entry R j) (sndT (entry A j)) m := by
  unfold selectorRange
  ipra_enter [ha] with [colour,hj] using [subst_colouredFilling,subst_entry]
  have col := coloured_column_at _ _ _ _ _ _ _ colour hj
  exact (colour_rows_at _ _ _ _ _ _ col.andE₂ ha).andE₁

#print axioms directed_selection_at
#print axioms selector_range_at
#print axioms coloured_selector_range

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame
