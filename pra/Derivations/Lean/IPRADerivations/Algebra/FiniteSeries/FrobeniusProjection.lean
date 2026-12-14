import IPRADerivations.Algebra.FiniteSeries.DoubleBelow
import IPRADerivations.Algebra.FiniteSeries.FrobeniusLeading

/-! # Recover the projected square from its low and high coefficient equations -/

set_option autoImplicit false
set_option maxHeartbeats 2300000
set_option maxRecDepth 7400

namespace LeanProofs.IPRA.Algebra.FiniteSeries

open_ipra
open Coefficients
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry sequence_decode)
open LeanProofs.IPRA.Foundations.SequenceComposition (entry_congr sequence_congr_bounded)

variable [Coefficients] {n : ℕ} {Γ : List (Fm PTm n)}

theorem frobenius_projection (q F R S N A Y p L E a h : PTm n)
    (hq : Γ ⊢[PRAAx] le two q) (hF : Γ ⊢[PRAAx] le one F) (hR : Γ ⊢[PRAAx] lt R (pw q F))
    (hp : Γ ⊢[PRAAx] le two p)
    (hA : Γ ⊢[PRAAx] jetVanish q F N A a) (hY : Γ ⊢[PRAAx] jetVanish q F N Y a)
    (top : Γ ⊢[PRAAx] jetBound q F N (jetPower q F R S N A two) (a+a+a))
    (eqn : Γ ⊢[PRAAx] Y ≐ jetAdd q F N (jetPower q F R S N A one) (jetPower q F R S N Y p))
    (factor : Γ ⊢[PRAAx] doubleBelow q F N E (jetAct q F R S N L (jetMul q F R S N Y Y)) (a+a+a))
    (norm : Γ ⊢[PRAAx] jetAdd q F N (jetZero q F N) E ≐ E)
    (back : Γ ⊢[PRAAx] jetScale q F N h (jetAdd q F N E E) ≐ E) :
    let act := jetAct q F R S N L
    Γ ⊢[PRAAx] jetAdd q F N (act (jetScale q F N h (jetPower q F R S N A two))) E ≐
      act (jetMul q F R S N Y Y) := by
  intro act
  have pos := le_trans Common.one_le_two hq
  have bound := jet_bound_act q F R S N L _ _ top
  refine (jet_add_congr _ _ _ (jet_act_scale _ _ _ _ _ _ _ _ pos hF) (.eqRefl E)).eqTrans ?_
  apply sequence_congr_bounded jetAddBody jetActBody
  ipra_enter [hi] with [hq,hF,hR,hp,hA,hY,eqn,factor,norm,back,bound] using
    [subst_jetAddData,subst_jetActData,subst_jetAct,subst_jetScale,subst_jetPower,subst_jetAdd,
      subst_jetMul,subst_jetVanish,subst_jetZero,subst_doubleBelow,subst_jetBound]
  refine (sequence_decode jetAddBody hi).eqSymm.eqTrans
    (Prf.eqTrans ?_ (sequence_decode jetActBody hi))
  refine double_below_entry _ _ _ _ _ _ _ _ _ hi factor ?_ bound back norm
  refine Prf.impI ?_
  refine (jet_act_at _ _ _ _ _ _ _ _ hi.wk).eqTrans (Prf.eqTrans ?_ (jet_act_at _ _ _ _ _ _ _ _ hi.wk).eqSymm)
  exact mul_pair_congr _ _ _ _ (.eqRefl _) (frobenius_leading _ _ _ _ _ _ _ _ _ _
    hq.wk hF.wk hR.wk hp.wk hA.wk hY.wk eqn.wk hi.wk .hyp0)

#print axioms frobenius_projection

end LeanProofs.IPRA.Algebra.FiniteSeries
