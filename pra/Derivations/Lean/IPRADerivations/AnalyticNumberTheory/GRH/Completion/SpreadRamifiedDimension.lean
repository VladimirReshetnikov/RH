import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadRamifiedBudget
import IPRADerivations.Foundations.PowerTactics
import IPRADerivations.Core.BinderTactics
import IPRADerivations.Core.InductTactics
import IPRADerivations.Core.RewriteTactics
import IPRADerivations.Core.LogicTactics

/-! The numerical consequence of the difference basis on a product
of cyclic orbits. If an orbit has side length Z = z+1, the retained
fraction of the source is z^f / Z^f. The dimension identity implies
the loss used for spread selection and the factor two used for the
index product. The identity itself is a hypothesis. -/

set_option autoImplicit false
set_option maxHeartbeats 550000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadRamifiedDimension

open_ipra

variable {n : ℕ} {Γ : List (Fm PTm n)}

def ratio (z f d s : PTm n) := pw (succ z) f*s ≐ pw z f*d

ipra_subst ratio

private theorem step (z j : PTm n)
    (ih : Γ ⊢[PRAAx] le (succ z*pw (succ z) j) (succ z*pw z j+j*pw (succ z) j)) :
    Γ ⊢[PRAAx] le (succ z*pw (succ z) (succ j))
      (succ z*pw z (succ j)+succ j*pw (succ z) (succ j)) := by
  ipra_rw* [pw_succ]
  ipra_le 𝔞 z * sl ih + 𝔞 j * 𝔞 (pw (succ z) j)

theorem boundary (z f : PTm n) :
    Γ ⊢[PRAAx] le (succ z*pw (succ z) f) (succ z*pw z f+f*pw (succ z) f) := by
  ipra_induct f
  · ipra_rw* [pw_zero]
    ipra_le!
  · ipra_step [ih]
    exact step _ _ ih

theorem estimates (z f d s : PTm n) (dims : Γ ⊢[PRAAx] ratio z f d s) :
    Γ ⊢[PRAAx] le s d ⋏ le (succ z*d) (succ z*s+f*d) := by
  unfold ratio at dims
  have pos := pw_one_le (Γ := Γ) (Common.one_le_succ z) f
  have sub : Γ ⊢[PRAAx] le (pw z f) (pw (succ z) f) := by
    ipra_pow_le with [le_succ_self z]
  refine .andI (Common.mul_cancel_le pos ?_) (Common.mul_cancel_le pos ?_)
  · ipra_rw [dims]
    exact mul_le_mul_right d sub
  · have loss := boundary (Γ := Γ) z f
    have eq := natEq dims
    ipra_le 𝔞 d * sl loss with (𝔞 z + 1) * eq

theorem index (z f d s : PTm n) (dims : Γ ⊢[PRAAx] ratio z f d s)
    (small : Γ ⊢[PRAAx] le (two*f) (succ z)) :
    Γ ⊢[PRAAx] le d (two*s) := by
  have paid := SpreadRamifiedBudget.loss two d s f (succ z) (Common.one_le_succ z) small
    (estimates z f d s dims).andE₂
  ipra_le sl paid

#print axioms estimates
#print axioms index

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadRamifiedDimension
