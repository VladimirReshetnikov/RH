import IPRADerivations.Algebra.FiniteSeries.Extend
import IPRADerivations.Algebra.FiniteSeries.SupportPower

/-! # Finite Taylor evaluation on jets

Evaluate the polynomial with coefficients given by the first m entries
of a program at a jet A. The truncation order N of the jet is independent
of m. A support restriction preserved by products and containing zero
passes from A to every such evaluation.
-/

set_option autoImplicit false
set_option maxHeartbeats 1400000
set_option maxRecDepth 7400

namespace LeanProofs.IPRA.Algebra.FiniteSeries

open_ipra

variable [Coefficients] {n : ℕ} {Γ : List (Fm PTm n)}

def taylorData (q F R S N A H : PTm n) :=
  pairT (pairT (pairT (pairT q F) (pairT R S)) (pairT N A)) H
omit [Coefficients] in
ipra_subst taylorData

def taylorBody (f : PTm 2) : PTm 2 :=
  let u := fstT (fstT (fstT (var 1)))
  let v := sndT (fstT (fstT (var 1)))
  let w := sndT (fstT (var 1))
  jetAct (fstT u) (sndT u) (fstT v) (sndT v) (fstT w)
    (inst2 f (var 0) (sndT (var 1)))
    (jetPower (fstT u) (sndT u) (fstT v) (sndT v) (fstT w) (sndT w) (var 0))

theorem taylor_body_at (f : PTm 2) (q F R S N A H i : PTm n) :
    Γ ⊢[PRAAx] inst2 (taylorBody f) i (taylorData q F R S N A H) ≐
      jetAct q F R S N (inst2 f i H) (jetPower q F R S N A i) := by
  ipra_eval [taylorBody,taylorData,subst_jetAct,subst_jetPower,subst_inst2]
  exact jet_act_congr _ _ _ _ _ (congrInst2 f (.eqRefl _) (snd_pair _ _)) (.eqRefl _)

def taylorAt (f : PTm 2) (q F R S N m A H : PTm n) :=
  jetSum (taylorBody f) q F N m (taylorData q F R S N A H)
omit [Coefficients] in
ipra_subst taylorAt [subst_jetSum,subst_taylorData]

theorem taylor_at_zero (f : PTm 2) (q F R S N A H : PTm n) :
    Γ ⊢[PRAAx] taylorAt f q F R S N zero A H ≐ jetZero q F N :=
  jet_sum_zero _ _ _ _ _

theorem taylor_at_succ (f : PTm 2) (q F R S N m A H : PTm n) :
    Γ ⊢[PRAAx] taylorAt f q F R S N (succ m) A H ≐
      jetAdd q F N (taylorAt f q F R S N m A H)
        (jetAct q F R S N (inst2 f m H) (jetPower q F R S N A m)) :=
  (jet_sum_succ _ _ _ _ _ _).eqTrans
    (jet_add_congr _ _ _ (.eqRefl _) (taylor_body_at _ _ _ _ _ _ _ _ _))

theorem taylor_at_congr (f g : PTm 2) (q F R S N m A H K : PTm n)
    (rows : Γ ⊢[PRAAx] Fm.all (lt (var 0) (Syn.shift m) ⟶
      inst2 f (var 0) (Syn.shift H) ≐ inst2 g (var 0) (Syn.shift K))) :
    Γ ⊢[PRAAx] taylorAt f q F R S N m A H ≐ taylorAt g q F R S N m A K := by
  unfold taylorAt
  refine jet_sum_congr _ _ _ _ _ _ _ _ ?_
  ipra_enter [hi] using [subst_taylorData]
  refine (taylor_body_at f _ _ _ _ _ _ _ _).eqTrans ?_
  exact (jet_act_congr _ _ _ _ _ (rows.allOpen.wk.impE hi) (.eqRefl _)).eqTrans
    (taylor_body_at g _ _ _ _ _ _ _ _).eqSymm

theorem taylor_at_support (s f : PTm 2) (x q F R S N m A H : PTm n)
    (hz : Γ ⊢[PRAAx] inst2 s zero x ≐ zero) (closed : Γ ⊢[PRAAx] supportClosed s x N)
    (hA : Γ ⊢[PRAAx] jetSupport s x q F N A) :
    Γ ⊢[PRAAx] jetSupport s x q F N (taylorAt f q F R S N m A H) := by
  unfold taylorAt
  refine jet_support_sum _ _ _ _ _ _ _ _ ?_
  ipra_enter [_hi] with [hz,closed,hA] using
    [subst_taylorData,subst_inst2,subst_supportClosed,subst_jetSupport]
  ipra_rw [taylor_body_at] using [subst_jetSupport]
  exact jet_support_act _ _ _ _ _ _ _ _ _ (jet_support_power _ _ _ _ _ _ _ _ _ hz closed hA)

#print axioms subst_taylorData
#print axioms taylor_body_at
#print axioms subst_taylorAt
#print axioms taylor_at_zero
#print axioms taylor_at_succ
#print axioms taylor_at_congr
#print axioms taylor_at_support

end LeanProofs.IPRA.Algebra.FiniteSeries
