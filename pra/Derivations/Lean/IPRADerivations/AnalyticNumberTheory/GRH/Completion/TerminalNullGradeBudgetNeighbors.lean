import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullGradeBudgetLive
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullSeriesLiftGrids

/-! Prepare charges from one upper bound on all partner marks at
a site. This permits a single table to be used with multiple edges. -/

set_option autoImplicit false
set_option maxHeartbeats 2000000
set_option maxRecDepth 7200

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.GradeBudget

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry sequence subst_sequence sequence_decode)
open LeanProofs.IPRA.Foundations.SequenceComposition (entry_congr)
open GaussianPolynomialDeterminantTerms (cell subst_cell)
open GaussianRationalFiberVandermonde (table subst_table table_lookup)
open TerminalNullChoice (neighborCharge subst_neighborCharge neighborTerm marked)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def chargeCell : PTm 3 :=
  neighborCharge (fstT (var 2)) (sndT (var 2)) (var 1) (var 0)

def chargeRows : PTm 2 :=
  let b := fstT (var 1)
  let z := sndT (var 1)
  table chargeCell b b (pairT (entry (fstT z) (var 0)) (entry (sndT z) (var 0)))

def neighbors (M H Q b : PTm n) := sequence chargeRows Q (pairT b (pairT M H))
ipra_subst neighbors

theorem neighbor_row (M H Q b s : PTm n) (hs : Γ ⊢[PRAAx] lt s Q) :
    Γ ⊢[PRAAx] entry (neighbors M H Q b) s ≐ table chargeCell b b (pairT (entry M s) (entry H s)) := by
  refine (sequence_decode chargeRows hs).eqTrans ?_
  ipra_eval [chargeRows,subst_table,subst_entry]

theorem neighbor_at (M H Q b s h i : PTm n)
    (hs : Γ ⊢[PRAAx] lt s Q) (hh : Γ ⊢[PRAAx] lt h b) (hi : Γ ⊢[PRAAx] lt i b) :
    Γ ⊢[PRAAx] cell (entry (neighbors M H Q b) s) h i ≐ neighborCharge (entry M s) (entry H s) i h := by
  ipra_rw [neighbor_row M H Q b s hs] using [subst_cell]
  refine (table_lookup chargeCell _ _ _ _ _ hh hi).eqTrans ?_
  ipra_eval [chargeCell,subst_neighborCharge]

theorem neighbor_mono (M t u i h : PTm n) (ht : Γ ⊢[PRAAx] le (marked t) (marked u)) :
    Γ ⊢[PRAAx] le (neighborCharge M t i h) (neighborCharge M u i h) :=
  Common.add_le_add (le_refl _) (mul_le_mul_right _ ht)

#print axioms neighbor_row
#print axioms neighbor_at
#print axioms neighbor_mono

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.GradeBudget
