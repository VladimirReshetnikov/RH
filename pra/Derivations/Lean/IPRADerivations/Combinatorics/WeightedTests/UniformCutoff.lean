import IPRADerivations.Core.LogicTactics
import IPRADerivations.Combinatorics.WeightedTests.SpreadResidueCount

/-! # A uniform bound on the selected terms of a weighted sum

Only indices with a nonzero mask require an estimate. The comparison
is cross-multiplied throughout, including when the list is empty. -/

set_option autoImplicit false
set_option maxHeartbeats 900000

namespace LeanProofs.IPRA.Combinatorics.WeightedTests

open_ipra
open LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadResidueCount (total restrict_at)

variable {n : ℕ} {Γ : List (Fm PTm n)}
variable {W L : PTm 2} {N x z D C B : PTm n}

def selectedBound (W L : PTm 2) (N x z D C : PTm n) :=
  Fm.all (lt (var 0) (Syn.shift N) ⟶
    neg (inst2 L (var 0) (Syn.shift z) ≐ zero) ⟶
      le (Syn.shift D*inst2 W (var 0) (Syn.shift x)) (Syn.shift C))

ipra_subst selectedBound [Syn.shift_subst,Syn.subst_shift,neg,subst_inst2]

theorem uniform_total (mask : Γ ⊢[PRAAx] Fm.all (le (inst2 L (var 0) (Syn.shift z)) one))
    (bound : Γ ⊢[PRAAx] selectedBound W L N x z D C) :
    Γ ⊢[PRAAx] le (D*total W L N x z) (N*C) := by
  unfold total
  ipra_sum_lin on N [hi]
  ipra_rw [restrict_at W L _ _ _]
  ipra_rcases eq_or_ne (inst2 L (var 0) (Syn.shift z)) zero as off | on with [hi]
  · ipra_rw [off,zero_mul,mul_zero]
    exact zero_le _
  have row := (bound.allOpen.wk.wk.impE hi).impE on
  exact le_trans (mul_le_mul_left _ (le_congr (.eqRefl _) (one_mul _)
    (mul_le_mul_right _ mask.allOpen.wk.wk))) row

theorem uniform_cutoff (hd : Γ ⊢[PRAAx] le one D) (count : Γ ⊢[PRAAx] le (B*N) D)
    (mask : Γ ⊢[PRAAx] Fm.all (le (inst2 L (var 0) (Syn.shift z)) one))
    (bound : Γ ⊢[PRAAx] selectedBound W L N x z D C) :
    Γ ⊢[PRAAx] le (B*total W L N x z) C := by
  apply Common.mul_cancel_le hd
  exact le_trans (le_congr (by ipra_ring) (by ipra_ring)
    (mul_le_mul_left B (uniform_total mask bound))) (mul_le_mul_right C count)

#print axioms uniform_total
#print axioms uniform_cutoff

end LeanProofs.IPRA.Combinatorics.WeightedTests
