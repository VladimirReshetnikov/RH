import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadPacketActionColumns

/-! An explicit trivial subgroup works for any packet. Every queried address uses the neutral row shift and the identity permutation on source columns. -/

set_option autoImplicit false
set_option maxHeartbeats 650000
set_option maxRecDepth 7000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadPacketBudget

open_ipra
open LeanProofs.IPRA.Analysis
open SpreadPacketAction (neutral neutral_at subst_neutral addresses addressRow)
open SpreadRestriction (inclusion)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def stay : PTm 2 := var 0

theorem inverse (d z : PTm n) : Γ ⊢[PRAAx] inclusion stay stay d d z := by
  unfold inclusion
  ipra_enter [hi]
  exact .andI hi (.eqRefl _)

theorem fixed_at (P : PTm 3) (r : PTm 2) (C d g y : PTm n)
    (a : Γ ⊢[PRAAx] neutral r C y) :
    Γ ⊢[PRAAx] addresses P r stay C d (inst2 zero g y) g y := by
  rw [show inst2 zero g y = zero by simp [inst2]]
  unfold addresses addressRow
  ipra_enter [hi,_hj] with [a] using [subst_neutral,subst_inst3]
  have e := neutral_at _ _ _ _ a hi
  exact congrInst3 _ e (.eqRefl _) (.eqRefl _)

#print axioms inverse
#print axioms fixed_at

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadPacketBudget
