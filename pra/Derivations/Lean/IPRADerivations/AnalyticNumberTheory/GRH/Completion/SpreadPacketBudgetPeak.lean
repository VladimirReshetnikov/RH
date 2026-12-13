import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadPacketBudgetProfile
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadPositiveDomination

/-! Bound the full panel by its identity coefficient using positivity and the unitary action. This estimate uses every group element and requires no arithmetic profile. -/

set_option autoImplicit false
set_option maxHeartbeats 650000
set_option maxRecDepth 7000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadPacketBudget

open_ipra
open LeanProofs.IPRA.Analysis
open SpreadGramEntries (Coordinates)
open SpreadPositiveWeight (coefficient)
open SpreadPositiveInteger (dominated)
open SpreadTranslatedUnitary (recorded subst_recorded action subst_action)

variable {n : ℕ} {Γ : List (Fm PTm n)}

theorem peak (C : Coordinates) (S : PTm 3) (p inv U : PTm 2) (G M d y R : PTm n)
    (rows : Γ ⊢[PRAAx] recorded C S G M d y R)
    (a : Γ ⊢[PRAAx] action S p inv U G M d y)
    (hm : Γ ⊢[PRAAx] le one M) (hd : Γ ⊢[PRAAx] le one d) :
    Γ ⊢[PRAAx] le (amount C G y) (G*inst2 (coefficient C) zero y) := by
  have hw := le_congr (.eqRefl _) rows.andE₂.andE₂.andE₁.eqSymm hd
  refine le_congr (amount_eq C G y hw).eqSymm (.eqRefl _) (sum_le_uniform_bound _ ?_)
  ipra_enter [hs] with [rows,a,hm,hd] using [subst_recorded,subst_action,subst_inst2]
  exact dominated C S _ _ _ _ _ rows hm hd p inv U _ a hs

#print axioms peak

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadPacketBudget
