import IPRADerivations.Analysis.LinearAlgebra.Fillings.GaussianFillingHeights
import IPRADerivations.Analysis.LinearAlgebra.Fillings.GaussianFillingSeed
import IPRADerivations.Foundations.TwoPrecisionDescent

/-! # The sum of the selected row indices

An increasing selection has its l-th index at least l. The sum over
the boxes of a diagram therefore takes its minimum at the initial
filling. A mismatch in even one box gives a strict inequality. -/

set_option autoImplicit false
set_option maxHeartbeats 710000

namespace LeanProofs.IPRA.Analysis.GaussianFillingAction

open_ipra
open LeanProofs.IPRA.AnalyticNumberTheory.GRH
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry)
open LeanProofs.IPRA.Foundations.TwoPrecisionDescent (sum_lt_of_le_and_lt)
open GaussianInitialSelectors (initialRows subst_initialRows initial_at)
open SourceCoefficientReductionInvariant (increasing_entry_ge)
open TerminalFillingDiagramRows (increasingFilling subst_increasingFilling increasing_filling_column
  decodedFilling decoded_increasing_filling differentAt)
open TerminalFillingProductAction (height subst_height retainedFillingCount)
open TerminalRowIncreasing (increasingRows subst_increasingRows)

variable {n : ℕ} {Γ : List (Fm PTm n)} {D P d h i k l : PTm n}

abbrev selectionBody := TerminalRowRanks.selectedRowB

def selectionSum (P h : PTm n) := ap2 (sumF selectionBody) h P
ipra_subst selectionSum

def selectorBody : PTm 2 :=
  selectionSum (entry (sndT (var 1)) (var 0)) (height (entry (fstT (var 1)) (var 0)))

def selectorSum (D P d : PTm n) := ap2 (sumF selectorBody) d (pairT D P)
ipra_subst selectorSum

theorem selectionBody_at (P l : PTm n) :
    Γ ⊢[PRAAx] inst2 selectionBody l P ≐ entry P l := by
  ipra_eval! [selectionBody,TerminalRowRanks.selectedRowB,subst_entry]

theorem selectorBody_at (D P k : PTm n) :
    Γ ⊢[PRAAx] inst2 selectorBody k (pairT D P) ≐
      selectionSum (entry P k) (height (entry D k)) := by
  ipra_eval! [selectorBody,subst_selectionSum,subst_entry,subst_height]

private theorem selection_bounds (hp : Γ ⊢[PRAAx] increasingRows P h) :
    Γ ⊢[PRAAx] .all (lt (var 0) (Syn.shift h) ⟶
      le (inst2 selectionBody (var 0) (Syn.shift (initialRows h)))
        (inst2 selectionBody (var 0) (Syn.shift P))) := by
  ipra_enter [hl] with [hp] using [subst_increasingRows,subst_initialRows]
  exact le_congr ((selectionBody_at _ _).eqTrans (initial_at _ _ hl)).eqSymm
    (selectionBody_at _ _).eqSymm (increasing_entry_ge _ _ _ hp hl)

theorem selection_min (hp : Γ ⊢[PRAAx] increasingRows P h) :
    Γ ⊢[PRAAx] le (selectionSum (initialRows h) h) (selectionSum P h) :=
  sum_le_params _ _ _ _ _ (selection_bounds hp)

theorem selection_lt (hp : Γ ⊢[PRAAx] increasingRows P h) (hl : Γ ⊢[PRAAx] lt l h)
    (ne : Γ ⊢[PRAAx] neg (entry P l ≐ entry (initialRows h) l)) :
    Γ ⊢[PRAAx] lt (selectionSum (initialRows h) h) (selectionSum P h) := by
  refine sum_lt_of_le_and_lt _ _ _ _ _ _ hl (selection_bounds hp) ?_
  refine lt_congr (selectionBody_at _ _).eqSymm (selectionBody_at _ _).eqSymm ?_
  exact Order.lt_of_le_of_ne (le_congr (initial_at _ _ hl).eqSymm (.eqRefl _)
    (increasing_entry_ge _ _ _ hp hl)) (Order.ne_symm ne)

private theorem selector_bounds (hp : Γ ⊢[PRAAx] increasingFilling D P d) :
    Γ ⊢[PRAAx] .all (lt (var 0) (Syn.shift d) ⟶
      le (inst2 selectorBody (var 0) (Syn.shift (pairT D (initialFilling D d))))
        (inst2 selectorBody (var 0) (Syn.shift (pairT D P)))) := by
  ipra_enter [hk] with [hp] using [subst_increasingFilling,subst_initialFilling]
  ipra_rw [selectorBody_at,selectorBody_at,initialFilling_at _ hk] using [subst_selectionSum]
  exact selection_min (increasing_filling_column hp hk)

theorem selector_min (hp : Γ ⊢[PRAAx] increasingFilling D P d) :
    Γ ⊢[PRAAx] le (selectorSum D (initialFilling D d) d) (selectorSum D P d) :=
  sum_le_params _ _ _ _ _ (selector_bounds hp)

theorem selector_lt (hp : Γ ⊢[PRAAx] increasingFilling D P d)
    (diff : Γ ⊢[PRAAx] differentAt D P (initialFilling D d) d k l) :
    Γ ⊢[PRAAx] lt (selectorSum D (initialFilling D d) d) (selectorSum D P d) := by
  unfold differentAt at diff
  ipra_rcases diff as ⟨hk,hl,ne⟩
  refine sum_lt_of_le_and_lt _ _ _ _ _ _ hk (selector_bounds hp) ?_
  ipra_rw [selectorBody_at,selectorBody_at,initialFilling_at _ hk] using [subst_selectionSum]
  ipra_rw [initialFilling_at _ hk] at ne using [subst_entry]
  exact selection_lt (increasing_filling_column hp hk) hl ne

theorem decoded_selector_min (hi : Γ ⊢[PRAAx] lt i (retainedFillingCount D d)) :
    Γ ⊢[PRAAx] le (selectorSum D (initialFilling D d) d) (selectorSum D (decodedFilling D d i) d) :=
  selector_min (decoded_increasing_filling hi)

theorem decoded_selector_lt (hi : Γ ⊢[PRAAx] lt i (retainedFillingCount D d))
    (diff : Γ ⊢[PRAAx] differentAt D (decodedFilling D d i) (initialFilling D d) d k l) :
    Γ ⊢[PRAAx] lt (selectorSum D (initialFilling D d) d) (selectorSum D (decodedFilling D d i) d) :=
  selector_lt (decoded_increasing_filling hi) diff

#print axioms subst_selectionSum
#print axioms subst_selectorSum
#print axioms selectionBody_at
#print axioms selectorBody_at
#print axioms selection_min
#print axioms selection_lt
#print axioms selector_min
#print axioms selector_lt
#print axioms decoded_selector_min
#print axioms decoded_selector_lt

end LeanProofs.IPRA.Analysis.GaussianFillingAction
