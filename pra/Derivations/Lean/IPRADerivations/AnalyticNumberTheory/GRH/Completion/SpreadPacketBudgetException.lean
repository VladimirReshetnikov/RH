import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadPacketBudgetPrice

/-! Separate the identity term in a weighted sum. Every other translate may have its own upper bound, with a common multiplier clearing the weights. -/

set_option autoImplicit false
set_option maxHeartbeats 650000
set_option maxRecDepth 7000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadPacketBudget

open_ipra
open LeanProofs.IPRA.Analysis
open SpreadResidueKernel (spike spike_at spike_sum)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def outside (w f : PTm 2) (G y x j B : PTm n) : Fm PTm n :=
  .all (lt (var 0) (Syn.shift G) ⟶ neg (zero ≐ var 0) ⟶
    le (Syn.shift j*inst2 w (var 0) (Syn.shift y)) (inst2 f (var 0) (Syn.shift x)*Syn.shift B))
ipra_subst outside [Syn.subst_shift,Syn.shift_subst]

private theorem include_zero (w : PTm 2) (y j g u : PTm n)
    (a : Γ ⊢[PRAAx] neg (zero ≐ g) ⟶ le (j*inst2 w g y) u) :
    Γ ⊢[PRAAx] le (j*inst2 w g y) (u+eqb zero g*(j*inst2 w zero y)) := by
  ipra_cases (eq_or_ne zero g) as [e,h] with [a]
  · ipra_rw [eqb_of_eq e,e.eqSymm] using [subst_inst2]
    ipra_le!
  · exact le_trans (a.impE h) (le_add_right _ _)

theorem apart (w f : PTm 2) (G y x j B : PTm n)
    (hg : Γ ⊢[PRAAx] le one G)
    (a : Γ ⊢[PRAAx] outside w f G y x j B) :
    Γ ⊢[PRAAx] le (j*ap2 (sumF w) G y) (ap2 (sumF f) G x*B + j*inst2 w zero y) := by
  have s := spike_sum zero G hg
  refine le_congr (.eqRefl _) (congrAdd (.eqRefl _)
    ((congrMul s (.eqRefl _)).eqTrans (one_mul _))) ?_
  ipra_sum_lin on G [hi] using [subst_inst2]
  rw [spike_at]
  exact include_zero _ _ _ _ _ (a.allOpen.wk.impE hi)

#print axioms apart

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadPacketBudget
