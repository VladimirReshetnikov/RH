import IPRADerivations.Algebra.FiniteSeries.JetWeights
import IPRADerivations.Algebra.FiniteSeries.TaylorWeights

/-! # Transport arbitrary degree weights through a linear substitution -/

set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option maxRecDepth 7400

namespace LeanProofs.IPRA.Algebra.FiniteSeries

open_ipra
open Coefficients

variable [Coefficients] {n : ℕ} {Γ : List (Fm PTm n)}

theorem degree_weights_eval (w : PTm 2) (q F R S d L p Z A : PTm n)
    (hq : Γ ⊢[PRAAx] le one q)
    (supp : Γ ⊢[PRAAx] jetSupport wordMask (pairT d L) q F (wordLength d L) Z)
    (hom : Γ ⊢[PRAAx] wordHomogeneous q F d L one Z) :
    let N := wordLength d L
    Γ ⊢[PRAAx] degreeWeights w q F d L (evalJet q F R S d N Z A) p ≐
      evalJet q F R S d N Z (jetWeights w q F (succ d) p A) := by
  dsimp only
  apply degree_weights_sum w (taylorBody jetEntry) (taylorBody jetEntry)
    q F d L p (succ d) _ _ hq
  ipra_enter [hi] with [hq,supp,hom] using [subst_taylorData,subst_wordLength,subst_jetSupport,
    subst_wordHomogeneous,subst_jetWeights]
  ipra_scope i sh Δ shifting [q,F,R,S,d,L,Z,A,p]
  have term := taylor_body_at (Γ := Δ) jetEntry q' F' R' S' (wordLength d' L') Z' A' i
  refine (degree_weights_congr _ _ _ _ _ _ term).eqTrans ?_
  refine (linear_power_act_weights _ _ _ _ _ _ _ _ _ _ _ hq supp hom).eqTrans
    (Prf.eqTrans ?_ (taylor_body_at _ _ _ _ _ _ _ _ _).eqSymm)
  refine jet_act_congr _ _ _ _ _ ?_ (.eqRefl _)
  exact (scalar_right_congr _ _ _ (jet_entry _ _)).eqTrans
    ((jet_entry _ _).eqTrans (jet_weights_at _ _ _ _ _ _ _ hi)).eqSymm

#print axioms degree_weights_eval

end LeanProofs.IPRA.Algebra.FiniteSeries
