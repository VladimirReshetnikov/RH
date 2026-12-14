import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullCouplingThetaEvaluateOrder
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullCouplingThetaSplitCurve
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullCouplingThetaClearedOrder
import IPRADerivations.Algebra.FiniteSeries.EvaluationMonomial
import IPRADerivations.Algebra.FiniteSeries.LinearOrder

/-! # Substitution in the isolated quadratic exponential

Compute the exponential on a univariate monomial. Its evaluation
has exactly the quadratic offset required for clearing. -/

set_option autoImplicit false
set_option maxHeartbeats 1700000
set_option maxRecDepth 7400

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.LiftSubst.Theta

open_ipra
open LeanProofs.IPRA.Algebra.FiniteSeries
open LeanProofs.IPRA.Algebra
open Primes (prime)
open Fermat (subst_prime)
open Coefficients
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry sequence subst_sequence sequence_decode)
open LeanProofs.IPRA.Foundations.SequenceComposition (entry_congr sequence_congr_bounded sequence_eq_of_entries)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def quadraticSeries (p k F R S d h : PTm n) :=
  let q := pw p k
  orderExp p k F R S (coeffUnit q F R S) (succ d)
    (jetMonomial q F (succ d) two h) (quo d two)
ipra_subst quadraticSeries [pw,subst_orderExp,subst_coeffUnit,subst_jetMonomial,quo]

theorem order_exp_congr (p k F R S X N m : PTm n) {A B : PTm n}
    (eq : Γ ⊢[PRAAx] A ≐ B) :
    Γ ⊢[PRAAx] orderExp p k F R S X N A m ≐ orderExp p k F R S X N B m := by
  ipra_rw [eq] using [subst_orderExp]

theorem eval_quadratic_series (p k F R S d L h Z : PTm n)
    (hp : Γ ⊢[PRAAx] prime p) (hq : Γ ⊢[PRAAx] le two (pw p k))
    (hF : Γ ⊢[PRAAx] le one F) (hR : Γ ⊢[PRAAx] lt R (pw (pw p k) F))
    (supp : Γ ⊢[PRAAx] jetSupport wordMask (pairT d L) (pw p k) F (wordLength d L) Z)
    (hom : Γ ⊢[PRAAx] wordHomogeneous (pw p k) F d L one Z) :
    let q := pw p k
    let N := wordLength d L
    Γ ⊢[PRAAx] evalJet q F R S d N Z (quadraticSeries p k F R S d h) ≐
      clearedExp p k F R S (coeffUnit q F R S) d L (quadraticTerm q F R S N h Z) (quo d two) := by
  let q := pw p k
  let N := wordLength d L
  have low := word_linear_vanish _ _ _ _ _ hom
  have ord := jet_vanish_act q F R S N h _ _ (jet_vanish_power q F R S N Z _ two low)
  have clear := cleared_order p k F R S (coeffUnit q F R S) d L _ (quo d two) hp hq hF hR
    (quadratic_support _ _ _ _ _ _ _ _ supp) ord
  refine (eval_order_exp _ _ _ _ _ _ _ _ _ _ _ _ hq hF hR low (le_refl _)).eqTrans
    (Prf.eqTrans ?_ clear.eqSymm)
  refine order_exp_congr _ _ _ _ _ _ _ _ ?_
  exact (eval_jet_monomial _ _ _ _ _ _ _ _ _ _ hq hF hR low (le_refl _)).eqTrans
    (offset_linear_act_power q F R S d L p h Z two hq hF hR supp hom).eqSymm

#print axioms order_exp_congr
#print axioms eval_quadratic_series

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.LiftSubst.Theta
