import IPRADerivations.Algebra.FiniteSeries.EvaluationWeights
import IPRADerivations.Algebra.FiniteSeries.JetMapDilation

/-! # Move a natural dilation across evaluation on a linear form

The coefficient of index i multiplies the i-th power of the form.
Every surviving monomial in that power has degree i. -/

set_option autoImplicit false
set_option maxHeartbeats 1300000
set_option maxRecDepth 7400

namespace LeanProofs.IPRA.Algebra.FiniteSeries

open_ipra
open Coefficients

variable [Coefficients] {n : ℕ} {Γ : List (Fm PTm n)}

theorem word_dilation_eval (q F R S d L p Z A : PTm n)
    (hq : Γ ⊢[PRAAx] le one q)
    (supp : Γ ⊢[PRAAx] jetSupport wordMask (pairT d L) q F (wordLength d L) Z)
    (hom : Γ ⊢[PRAAx] wordHomogeneous q F d L one Z) :
    let N := wordLength d L
    Γ ⊢[PRAAx] wordDilation q F d L p (evalJet q F R S d N Z A) ≐
      evalJet q F R S d N Z (jetDilation q F (succ d) p A) := by
  refine (degree_weights_eval (pw (var 1) (var 0)) q F R S d L p Z A hq supp hom).eqTrans ?_
  exact eval_jet_congr _ _ _ _ _ _ (.eqRefl _) (jet_weights_dilation _ _ _ _ _)

#print axioms word_dilation_eval

end LeanProofs.IPRA.Algebra.FiniteSeries
