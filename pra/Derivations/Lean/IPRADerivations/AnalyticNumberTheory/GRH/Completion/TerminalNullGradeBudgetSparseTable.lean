import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullGradeBudgetRowFlags
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullChoiceSparse

/-! # Tariffs indexed by the actual row of the filling

At site s use its own selected indices together with the union of
the selected indices of its incoming and outgoing neighbors. The
table works for every edge, even before the proof that the selections
agree on the relevant orbits. -/

set_option autoImplicit false
set_option maxHeartbeats 1700000
set_option maxRecDepth 8500

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.GradeBudget

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry sequence sequence_decode)
open GaussianPolynomialDeterminantTerms (cell subst_cell)
open GaussianRationalFiberVandermonde (table subst_table table_lookup)
open TerminalNullChoice (sparseCharge subst_sparseCharge)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def sparseFee (M A B Q r s i h : PTm n) :=
  sparseCharge (entry M s) (entry (envelope M A B Q r) s) (rowFlag (entry M s) i)
    (entry (envelope (flagColumn M Q i) A B Q r) s) h

ipra_subst sparseFee

def sparseCell : PTm 3 :=
  let z := sndT (var 2)
  let y := fstT z
  let x := sndT z
  sparseFee (fstT y) (fstT (sndT y)) (sndT (sndT y)) (fstT x) (sndT x)
    (fstT (var 2)) (var 1) (var 0)

def sparseRows : PTm 2 :=
  let b := fstT (var 1)
  table sparseCell b b (pairT (var 0) (sndT (var 1)))

def sparseTable (M A B Q r b : PTm n) :=
  sequence sparseRows Q (pairT b (pairT (pairT M (pairT A B)) (pairT Q r)))

ipra_subst sparseTable

theorem sparse_row (M A B Q r b s : PTm n) (hs : Γ ⊢[PRAAx] lt s Q) :
    Γ ⊢[PRAAx] entry (sparseTable M A B Q r b) s ≐
      table sparseCell b b (pairT s (pairT (pairT M (pairT A B)) (pairT Q r))) := by
  refine (sequence_decode sparseRows hs).eqTrans ?_
  ipra_eval [sparseRows,subst_table]

theorem sparse_at (M A B Q r b s h i : PTm n)
    (hs : Γ ⊢[PRAAx] lt s Q) (hh : Γ ⊢[PRAAx] lt h b) (hi : Γ ⊢[PRAAx] lt i b) :
    Γ ⊢[PRAAx] cell (entry (sparseTable M A B Q r b) s) h i ≐ sparseFee M A B Q r s i h := by
  ipra_rw [sparse_row _ _ _ _ _ _ _ hs] using [subst_cell]
  refine (table_lookup sparseCell _ _ _ _ _ hh hi).eqTrans ?_
  ipra_eval [sparseCell,subst_sparseFee]

#print axioms sparse_row
#print axioms sparse_at

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.GradeBudget
