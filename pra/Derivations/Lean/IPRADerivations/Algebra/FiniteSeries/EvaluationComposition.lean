import IPRADerivations.Algebra.FiniteSeries.EvaluationLinear
import IPRADerivations.Algebra.FiniteSeries.EvaluationProduct

/-! # Associativity of finite substitution

The degree bound ensures the discarded part of the intermediate
series has no effect on the output. The outer polynomial can have
an independent term count, including the empty sum, and may read
its coefficients from an arbitrary program. -/

set_option autoImplicit false
set_option maxHeartbeats 1350000
set_option maxRecDepth 7400

namespace LeanProofs.IPRA.Algebra.FiniteSeries

open_ipra
open Coefficients

variable [Coefficients] {n : ℕ} {Γ : List (Fm PTm n)}

theorem eval_jet_taylor_comp (f : PTm 2) (q F R S d N m Z A B a : PTm n)
    (hq : Γ ⊢[PRAAx] le two q) (hF : Γ ⊢[PRAAx] le one F) (hR : Γ ⊢[PRAAx] lt R (pw q F))
    (low : Γ ⊢[PRAAx] jetVanish q F N Z a) (cut : Γ ⊢[PRAAx] le N (a * succ d)) :
    Γ ⊢[PRAAx] evalJet q F R S d N Z (taylorAt f q F R S (succ d) m A B) ≐
      taylorAt f q F R S N m (evalJet q F R S d N Z A) B := by
  apply eval_jet_sum (taylorBody f) (taylorBody f) q F R S d N Z m
    (taylorData q F R S (succ d) A B) (taylorData q F R S N (evalJet q F R S d N Z A) B)
    (le_trans Common.one_le_two hq)
  ipra_enter [_hi] with [hq,hF,hR,low,cut] using [subst_taylorData,subst_evalJet,subst_jetVanish,pw]
  refine (eval_jet_congr _ _ _ _ _ _ (.eqRefl _) (taylor_body_at _ _ _ _ _ _ _ _ _)).eqTrans ?_
  refine (eval_jet_act _ _ _ _ _ _ _ _ _ hq hF hR).eqTrans (Prf.eqTrans ?_ (taylor_body_at _ _ _ _ _ _ _ _ _).eqSymm)
  exact jet_act_congr _ _ _ _ _ (.eqRefl _) (eval_jet_power _ _ _ _ _ _ _ _ _ _ hq hF hR low cut)

theorem eval_jet_comp (q F R S d N e Z A B a : PTm n)
    (hq : Γ ⊢[PRAAx] le two q) (hF : Γ ⊢[PRAAx] le one F) (hR : Γ ⊢[PRAAx] lt R (pw q F))
    (low : Γ ⊢[PRAAx] jetVanish q F N Z a) (cut : Γ ⊢[PRAAx] le N (a * succ d)) :
    Γ ⊢[PRAAx] evalJet q F R S d N Z (evalJet q F R S e (succ d) A B) ≐
      evalJet q F R S e N (evalJet q F R S d N Z A) B :=
  eval_jet_taylor_comp jetEntry q F R S d N (succ e) Z A B a hq hF hR low cut

theorem eval_jet_comp_same (q F R S d Z A B : PTm n)
    (hq : Γ ⊢[PRAAx] le two q) (hF : Γ ⊢[PRAAx] le one F) (hR : Γ ⊢[PRAAx] lt R (pw q F))
    (low : Γ ⊢[PRAAx] jetVanish q F (succ d) Z one) :
    let ev := evalJet q F R S d (succ d)
    Γ ⊢[PRAAx] ev Z (ev A B) ≐ ev (ev Z A) B :=
  eval_jet_comp _ _ _ _ _ _ _ _ _ _ _ hq hF hR low
    (le_congr (.eqRefl _) (one_mul _).eqSymm (le_refl _))

#print axioms eval_jet_taylor_comp
#print axioms eval_jet_comp
#print axioms eval_jet_comp_same

end LeanProofs.IPRA.Algebra.FiniteSeries
