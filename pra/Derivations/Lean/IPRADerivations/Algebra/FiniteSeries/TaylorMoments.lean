import IPRADerivations.Algebra.FiniteSeries.TaylorEvaluation
import IPRADerivations.Algebra.FiniteSeries.SumTranspose
import IPRADerivations.Algebra.FiniteSeries.JetMapSums

/-! # Taylor sums expressed by sums of powers

Use the same row program for every exponent. The power program
takes a row h and a pair (j, data), where j is the exponent. -/

set_option autoImplicit false
set_option maxHeartbeats 1300000
set_option maxRecDepth 7400

namespace LeanProofs.IPRA.Algebra.FiniteSeries

open_ipra
open Coefficients

variable [Coefficients] {n : ℕ} {Γ : List (Fm PTm n)}

def powerCell (f : PTm 2) : PTm 2 :=
  let z := sndT (var 1)
  let u := fstT (fstT (fstT z))
  let v := sndT (fstT (fstT z))
  let w := sndT (fstT z)
  jetPower (fstT u) (sndT u) (fstT v) (sndT v) (fstT w)
    (inst2 f (var 0) (sndT w)) (fstT (var 1))

theorem power_cell_at (f : PTm 2) (q F R S N x H j h : PTm n) :
    Γ ⊢[PRAAx] inst2 (powerCell f) h (pairT j (taylorData q F R S N x H)) ≐
      jetPower q F R S N (inst2 f h x) j := by
  ipra_eval [powerCell,taylorData,subst_jetPower,subst_inst2]
  exact jet_power_congr _ _ _ _ _ (congrInst2 f (.eqRefl _) (snd_pair _ _).fstE.sndE.sndE) (.eqRefl _)

def momentBody (u b : PTm 2) : PTm 2 :=
  let u₁ := fstT (fstT (fstT (var 1)))
  let v := sndT (fstT (fstT (var 1)))
  let w := sndT (fstT (var 1))
  jetAct (fstT u₁) (sndT u₁) (fstT v) (sndT v) (fstT w)
    (inst2 u (var 0) (sndT (var 1))) (inst2 b (var 0) (sndT w))

theorem moment_body_at (u b : PTm 2) (q F R S N y H j : PTm n) :
    Γ ⊢[PRAAx] inst2 (momentBody u b) j (taylorData q F R S N y H) ≐
      jetAct q F R S N (inst2 u j H) (inst2 b j y) := by
  ipra_eval [momentBody,taylorData,subst_jetAct,subst_inst2]
  refine jet_act_congr _ _ _ _ _ (congrInst2 u (.eqRefl _) (snd_pair _ _)) ?_
  exact congrInst2 b (.eqRefl _) (fst_pair _ _).sndE.sndE

def momentSum (u b : PTm 2) (q F R S N k y H : PTm n) :=
  jetSum (momentBody u b) q F N k (taylorData q F R S N y H)
omit [Coefficients] in
ipra_subst momentSum [subst_jetSum,subst_taylorData]

def taylorCell (u f : PTm 2) : PTm 2 :=
  let z := sndT (var 1)
  let a := fstT (fstT (fstT z))
  let v := sndT (fstT (fstT z))
  let w := sndT (fstT z)
  jetAct (fstT a) (sndT a) (fstT v) (sndT v) (fstT w)
    (inst2 u (var 0) (sndT z))
    (jetPower (fstT a) (sndT a) (fstT v) (sndT v) (fstT w)
      (inst2 f (fstT (var 1)) (sndT w)) (var 0))

theorem taylor_cell_at (u f : PTm 2) (q F R S N x H h j : PTm n) :
    Γ ⊢[PRAAx] inst2 (taylorCell u f) j (pairT h (taylorData q F R S N x H)) ≐
      jetAct q F R S N (inst2 u j H) (jetPower q F R S N (inst2 f h x) j) := by
  ipra_eval [taylorCell,taylorData,subst_jetAct,subst_jetPower,subst_inst2]
  refine jet_act_congr _ _ _ _ _ (congrInst2 u (.eqRefl _) (snd_pair _ _).sndE) ?_
  exact jet_power_congr _ _ _ _ _ (congrInst2 f (fst_pair _ _) (snd_pair _ _).fstE.sndE.sndE) (.eqRefl _)

#print axioms power_cell_at
#print axioms moment_body_at
#print axioms taylor_cell_at

end LeanProofs.IPRA.Algebra.FiniteSeries
