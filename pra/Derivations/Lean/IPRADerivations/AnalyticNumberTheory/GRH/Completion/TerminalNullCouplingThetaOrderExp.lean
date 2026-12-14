import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullCouplingThetaJetOrder
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullCouplingThetaJetTotal

/-! Clear twice the exponential order in each summand.

At order i this uses degree i+i. It pays for p^i i! and splits
additively in products. The argument will carry the rest of the
clearing power, which depends on its homogeneous degree. -/

set_option autoImplicit false
set_option maxHeartbeats 1400000
set_option maxRecDepth 7400

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.LiftSubst.Theta

open_ipra
open LeanProofs.IPRA.Algebra.FiniteSeries
open LeanProofs.IPRA.Algebra
open Primes (prime)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def orderExpBody : PTm 2 :=
  let v := sndT (var 1)
  let a := fstT (fstT v)
  let b := sndT (fstT v)
  let c := fstT (sndT v)
  let e := sndT (sndT v)
  jetMainTerm (fstT a) (sndT a) (fstT b) (sndT b) (fstT c) (sndT c)
    (var 0 + var 0) (fstT (var 1)) (sndT e) (var 0)

theorem order_exp_at (p k F R S X N A i : PTm n) :
    Γ ⊢[PRAAx] inst2 orderExpBody i (jetMainData p k F R S X zero N A) ≐
      jetMainTerm p k F R S X (i+i) N A i := by
  ipra_eval [orderExpBody,jetMainData,mainData,subst_jetMainTerm]

def orderExp (p k F R S X N A m : PTm n) :=
  jetSum orderExpBody (pw p k) F N (succ m) (jetMainData p k F R S X zero N A)
ipra_subst orderExp [subst_jetSum,subst_jetMainData,pw]

theorem order_exp_graded (p k F R S X N A a m : PTm n)
    (hA : Γ ⊢[PRAAx] jetVanish (pw p k) F N A a) :
    Γ ⊢[PRAAx] gradedThrough orderExpBody (pw p k) F N (jetMainData p k F R S X zero N A) a m := by
  unfold gradedThrough
  ipra_enter [_hi] with [hA] using [subst_jetVanish,subst_jetMainData,pw]
  ipra_rw [order_exp_at] using [subst_jetVanish]
  exact jet_vanish_scale _ _ _ _ _ _ (jet_vanish_act _ _ _ _ _ _ _ _ (jet_vanish_power _ _ _ _ _ _ _ _ hA))

#print axioms order_exp_at
#print axioms order_exp_graded

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.LiftSubst.Theta
