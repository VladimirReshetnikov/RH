import IPRADerivations.Foundations.PowerStaircase
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadSplitFieldPrime

/-! The factor from the value of the identity class is the
product of p^i for i < N. Squaring that product and adjoining
the N diagonal digits recovers the ambient matrix volume. -/

set_option autoImplicit false
set_option maxHeartbeats 510000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadSplit.Green

open_ipra exports
open SpreadSingular (survivors subst_survivors)
open SpreadDualVolume (dimension matrices subst_dimension subst_matrices)

variable {n : ℕ} {Γ : List (Fm PTm n)}

theorem matrix_volume (p r k s : PTm n) (hp : Γ ⊢[PRAAx] le one p) :
    let N := dimension r k
    let V := pw (staircase p N) s
    Γ ⊢[PRAAx] V*V*pw (pw p N) s ≐ matrices p r k s := by
  intro N V
  have e := congrAp2 powF (.eqRefl s) (square p N hp).andE₂
  ipra_rw* [pw_mul_bases] at e
  exact e

#print axioms matrix_volume

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadSplit.Green
