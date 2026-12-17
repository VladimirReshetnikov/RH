import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalFlagFirstFailure
import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalFlagPhaseSamples

/-! # Sign cancellation at the selected flag position

The equality with a sum of correlations is needed only if the search
finds an obstruction. Both the equality and the action can use this
position in their parameters. -/

set_option autoImplicit false
set_option maxHeartbeats 1000000
set_option maxRecDepth 30000

namespace LeanProofs.IPRA.Analysis.RationalTailSystem

open_ipra
open RationalMatrixAlgebra

variable {n : ℕ} {Γ : List (Fm PTm n)} {E a H A B u s h M m : PTm n}

def selectedSign (E a H A B u s h M m : PTm n) :=
  let j := failedProbe A B u s h
  lt j s ⟶ signTwistAt E a H A B u j h M m

ipra_subst selectedSign [subst_failedProbe,subst_signTwistAt]

theorem selected_of_signs (laws : Γ ⊢[PRAAx] signTwists E a H A B u s h M m) :
    Γ ⊢[PRAAx] selectedSign E a H A B u s h M m := by
  unfold selectedSign
  ipra_enter [pos] with [laws] using [subst_signTwists]
  ipra_elim laws at (failedProbe A B u s h) with [pos] using [signTwists,subst_signTwistAt]

theorem selected_of_samples {G X Y T i p q : PTm 2} {N b d x : PTm n} :
    let j := failedProbe A B u s h
    (Γ ⊢[PRAAx] lt j s ⟶ matEq M (amplitude G X Y N b d m x) m m) →
    (Γ ⊢[PRAAx] lt j s ⟶ sampleAction G X Y T i p q N b d m x E a H A B u j h) →
    (Γ ⊢[PRAAx] selectedSign E a H A B u s h M m) := by
  intro j value action
  exact .impI (twist_of_samples (value.wk.impE Prf.hyp0) (action.wk.impE Prf.hyp0))

#print axioms selected_of_signs
#print axioms selected_of_samples

end LeanProofs.IPRA.Analysis.RationalTailSystem
