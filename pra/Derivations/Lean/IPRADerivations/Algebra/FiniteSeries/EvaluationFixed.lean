import IPRADerivations.Algebra.FiniteSeries.JetEvaluation

/-! # The coefficient unit fixes every Taylor evaluation

The zeroth power is the unit series. Since every higher power is
fixed by multiplication by that series, so is the weighted sum.
No normalization assumption on the argument or the weights is needed. -/

set_option autoImplicit false
set_option maxHeartbeats 1250000
set_option maxRecDepth 7400

namespace LeanProofs.IPRA.Algebra.FiniteSeries

open_ipra
open Coefficients

variable [Coefficients] {n : ℕ} {Γ : List (Fm PTm n)}

theorem taylor_at_fixed (f : PTm 2) (q F R S N m Y A : PTm n)
    (hq : Γ ⊢[PRAAx] le two q) (hF : Γ ⊢[PRAAx] le one F) (hR : Γ ⊢[PRAAx] lt R (pw q F)) :
    let v := taylorAt f q F R S N m Y A
    Γ ⊢[PRAAx] jetAct q F R S N (coeffUnit q F R S) v ≐ v := by
  have pos := le_trans Common.one_le_two hq
  refine (jet_const_mul _ _ _ _ _ _ _ pos).eqSymm.eqTrans (jet_sum_product _ _ _ _ _ _ _ _ _ _ _ pos ?_)
  ipra_enter [_hi] with [hq,hF,hR,pos] using [subst_taylorData,subst_jetConst,subst_coeffUnit,pw]
  ipra_scope i sh Δ shifting [q,F,R,S,N,Y,A]
  have hit := taylor_body_at (Γ := Δ) f q' F' R' S' N' Y' A' i
  refine (jet_mul_comm _ _ _ _ _ _ _ pos hF).eqTrans ?_
  refine (jet_mul_congr _ _ _ _ _ hit (.eqRefl _)).eqTrans (Prf.eqTrans ?_ hit.eqSymm)
  refine (jet_act_mul _ _ _ _ _ _ _ _ hq hF hR).eqTrans (jet_act_congr _ _ _ _ _ (.eqRefl _) ?_)
  exact (jet_mul_comm _ _ _ _ _ _ _ pos hF).eqTrans (jet_power_unit _ _ _ _ _ _ _ hq hF hR)

theorem eval_jet_fixed (q F R S d N Y A : PTm n)
    (hq : Γ ⊢[PRAAx] le two q) (hF : Γ ⊢[PRAAx] le one F) (hR : Γ ⊢[PRAAx] lt R (pw q F)) :
    let v := evalJet q F R S d N Y A
    Γ ⊢[PRAAx] jetAct q F R S N (coeffUnit q F R S) v ≐ v :=
  taylor_at_fixed jetEntry q F R S N (succ d) Y A hq hF hR

#print axioms taylor_at_fixed
#print axioms eval_jet_fixed

end LeanProofs.IPRA.Algebra.FiniteSeries
