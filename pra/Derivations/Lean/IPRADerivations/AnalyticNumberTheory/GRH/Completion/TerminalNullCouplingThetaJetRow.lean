import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullCouplingThetaJetPascal
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullCouplingThetaJetSingleton

/-! Accumulate binomial terms as finite coefficient tables with an independent row length. -/

set_option autoImplicit false
set_option maxHeartbeats 1110000
set_option maxRecDepth 7100

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.LiftSubst.Theta

open_ipra
open LeanProofs.IPRA.Analysis


variable {n : ℕ} {Γ : List (Fm PTm n)}

def jetRowBody : PTm 2 :=
  let a := fstT (fstT (var 1))
  let b := sndT (fstT (var 1))
  let c := fstT (sndT (var 1))
  let d := sndT (sndT (var 1))
  jetCell (fstT a) (sndT a) (fstT b) (sndT b) (fstT c) (sndT c) (fstT d) (sndT d) (var 0)

theorem jet_row_body (q F R S N A B m i : PTm n) :
    Γ ⊢[PRAAx] inst2 jetRowBody i (tripleData q F R S N A B m) ≐ jetCell q F R S N A B m i := by
  ipra_eval [jetRowBody,tripleData,subst_jetCell]

def jetRow (q F R S N A B m t : PTm n) :=
  jetSum jetRowBody q F N t (tripleData q F R S N A B m)
ipra_subst jetRow [subst_jetSum,subst_tripleData]

theorem jet_row_succ (q F R S N A B m t : PTm n) :
    Γ ⊢[PRAAx] jetRow q F R S N A B m (succ t) ≐
      jetAdd q F N (jetRow q F R S N A B m t) (jetCell q F R S N A B m t) :=
  (jet_sum_succ _ _ _ _ _ _).eqTrans (jet_add_congr _ _ _ (.eqRefl _)
    (jet_row_body _ _ _ _ _ _ _ _ _))

theorem jet_row_one (q F R S N A B m : PTm n) (hq : Γ ⊢[PRAAx] le one q) :
    Γ ⊢[PRAAx] jetRow q F R S N A B m one ≐ jetCell q F R S N A B m zero :=
  jet_sum_one _ _ _ _ _ _ _ hq (jet_row_body _ _ _ _ _ _ _ _ _)

#print axioms jet_row_body
#print axioms jet_row_succ
#print axioms jet_row_one

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.LiftSubst.Theta
