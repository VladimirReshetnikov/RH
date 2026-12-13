import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadPacketBudgetPanel

/-! Construct the link data for an arbitrary packet satisfying the direct panel estimate. All coset, closed-locus and residual obligations are discharged uniformly at the computed peak. -/

set_option autoImplicit false
set_option maxHeartbeats 650000
set_option maxRecDepth 7000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadPacketBudget

open_ipra
open LeanProofs.IPRA.Analysis
open SpreadGramEntries (Coordinates)
open SpreadLinkReduction (tests selected)
open SpreadLinkPayment (main)
open SpreadTranslatedArray (coordinates cost)
open SpreadRamifiedBudget (accuracy)
open SpreadProjectedOrbit (Links price)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def links (S : PTm 3) (b : PTm n) : Links n :=
  ⟨tables (coordinates S), zero, zero, one, zero, zero, zero, pw b (num 10), zero⟩

def budget (S : PTm 3) (G M d y b v : PTm n) :=
  fits (coordinates S) G y b v (main G d (accuracy b) (accuracy b) (cost S G M d y))

theorem panel_tests (C : Coordinates) (p : PTm 2) (G d y R b v : PTm n)
    (hb : Γ ⊢[PRAAx] le (num 3) b)
    (e : Γ ⊢[PRAAx] fits C G y b v (main G d (accuracy b) (accuracy b) R)) :
    Γ ⊢[PRAAx] tests C (tables C) p zero G d y R zero one b
      zero zero zero (pw b (num 10)) zero v := by
  let i := selected C (tables C) zero G b zero y zero
  refine .andI (dimensions b hb) (.andI (all_rows G zero) (.orI₂ ?_))
  exact .andI (le_refl one) (.andI (one_coset p G y (pairT i zero))
    (.andI (no_minors p zero G _ zero y zero i (pairT i zero))
      (.andI (no_exceptions G (pairT i zero)) (exact_open C G y b zero i (pairT i zero) v _ e))))

theorem of_budget (S : PTm 3) (p : PTm 2) (G M d y b v : PTm n)
    (hb : Γ ⊢[PRAAx] le (num 3) b) (e : Γ ⊢[PRAAx] budget S G M d y b v) :
    Γ ⊢[PRAAx] price (links S b) S p G M d y b v :=
  panel_tests (coordinates S) p G d y (cost S G M d y) b v hb e

#print axioms panel_tests
#print axioms of_budget

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadPacketBudget
