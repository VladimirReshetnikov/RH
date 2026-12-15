import IPRADerivations.Algebra.FiniteSeries.ExponentialEvaluation
import IPRADerivations.Algebra.FiniteSeries.ExponentialDilation
import IPRADerivations.Algebra.FiniteSeries.QuadraticSeries
import IPRADerivations.Algebra.FiniteSeries.EvaluationMonomial
import IPRADerivations.Algebra.FiniteSeries.LinearOrder

/-! # Substitute a linear form into a quadratic exponential -/

set_option autoImplicit false
set_option maxHeartbeats 2400000
set_option maxRecDepth 7400

namespace LeanProofs.IPRA.Algebra.FiniteSeries

open_ipra
open Coefficients
open LeanProofs.IPRA.AnalyticNumberTheory.Primes (prime)
open LeanProofs.IPRA.AnalyticNumberTheory.Fermat (subst_prime)
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry)
open LeanProofs.IPRA.Foundations.SequenceComposition (entry_congr sequence_eq_of_entries)

variable [Coefficients] {n : ℕ} {Γ : List (Fm PTm n)}

def quadraticTerm (q F R S N h Z : PTm n) :=
  jetAct q F R S N h (jetPower q F R S N Z two)
omit [Coefficients] in
ipra_subst quadraticTerm [subst_jetAct,subst_jetPower]

theorem quadratic_support (q F R S d L h Z : PTm n)
    (supp : Γ ⊢[PRAAx] jetSupport wordMask (pairT d L) q F (wordLength d L) Z) :
    let N := wordLength d L
    Γ ⊢[PRAAx] jetSupport wordMask (pairT d L) q F N (quadraticTerm q F R S N h Z) :=
  jet_support_act _ _ _ _ _ _ _ _ _
    (jet_support_power _ _ _ _ _ _ _ _ _ (word_mask_zero _ _) (word_support_closed _ _) supp)

theorem eval_quadratic_series [ModularCoefficients] (p k F R S d L h Z : PTm n)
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

#print axioms quadratic_support
#print axioms eval_quadratic_series

end LeanProofs.IPRA.Algebra.FiniteSeries
