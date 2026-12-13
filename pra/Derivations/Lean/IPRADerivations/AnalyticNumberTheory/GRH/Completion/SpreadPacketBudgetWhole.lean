import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadPacketBudgetResidual

/-! In the absence of closed places the empty assignment has one coset. Neither mask changes the energy of the computed integer panel. -/

set_option autoImplicit false
set_option maxHeartbeats 650000
set_option maxRecDepth 7000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadPacketBudget

open_ipra
open LeanProofs.IPRA.Analysis
open SpreadFixerAbsorption (remainder)
open SpreadFixerGram (cosets labels)
open SpreadFixerScore (empty)
open SpreadFixerClosed (family)
open SpreadMinorUnion (covers)
open SpreadResidueCount (total restrict restrict_at)
open SpreadLinkEnergy (energy coefficient panel)
open SpreadGramEntries (Coordinates)

variable {n : ℕ} {Γ : List (Fm PTm n)}

theorem all_rows (G z : PTm n) : Γ ⊢[PRAAx] empty one G z := by
  unfold empty
  ipra_enter [_hg]
  simp [inst2,one]
  exact .eqRefl _

theorem one_coset (p : PTm 2) (G y z : PTm n) :
    Γ ⊢[PRAAx] cosets p one zero G one y z := by
  unfold cosets labels
  ipra_enter [_hg]
  refine .andI ?_ ?_
  · simp only [inst2,PTm.subst_zero]
    exact le_refl _
  · ipra_enter [_hh]
    simp [inst2,one]
    exact eqb_of_eq (.eqRefl _)

theorem no_minors (p : PTm 2) (I G q r y z i u : PTm n) :
    Γ ⊢[PRAAx] family p one zero zero zero zero zero zero zero zero I G q zero r y z i u := by
  unfold family
  ipra_enter [hl]
  exact .botE _ (lt_irrefl zero _ (lt_of_le_of_lt (zero_le _) hl))

theorem no_exceptions (G u : PTm n) :
    Γ ⊢[PRAAx] covers zero zero G zero u := by
  unfold covers
  ipra_enter [_hg]
  simp only [inst2,PTm.subst_zero]
  exact .andI (zero_le _) (.impI (.eqRefl _))

theorem whole (A : PTm 2) (G y z u : PTm n) :
    Γ ⊢[PRAAx] energy A one (remainder zero) G y z u ≐ ap2 (sumF (coefficient A)) G y := by
  unfold energy total
  apply sum_congr_bounded
  ipra_enter [_hg]
  ipra_rw [restrict_at _ (remainder zero),restrict_at _ one]
  simp [inst2,remainder,one]
  exact (congrMul (monus_zero _) (one_mul _)).eqTrans (one_mul _)

#print axioms all_rows
#print axioms one_coset
#print axioms no_minors
#print axioms no_exceptions
#print axioms whole

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadPacketBudget
