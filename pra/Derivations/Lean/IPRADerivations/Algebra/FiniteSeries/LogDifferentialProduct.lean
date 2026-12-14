import IPRADerivations.Algebra.FiniteSeries.LogDifferentialLaw
import IPRADerivations.Algebra.FiniteSeries.LogWeightSums
import IPRADerivations.Algebra.FiniteSeries.RootPowerAction
import IPRADerivations.Algebra.FiniteSeries.SparseEvaluation
import IPRADerivations.Algebra.FiniteSeries.RightProductCongruence

/-! # Recover the differential after multiplying by a series of positive order

At precision d+1 the case sI = d already vanishes in the product.
This lets the divided table end at degree d−1 even when I = d. -/

set_option autoImplicit false
set_option maxHeartbeats 1850000
set_option maxRecDepth 7400

namespace LeanProofs.IPRA.Algebra.FiniteSeries

open_ipra
open Coefficients
open LeanProofs.IPRA.AnalyticNumberTheory.Primes (prime)
open LeanProofs.IPRA.AnalyticNumberTheory.Fermat (subst_prime)
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry)
open LeanProofs.IPRA.Foundations.SequenceComposition (entry_congr)

variable [Coefficients] {n : ℕ} {Γ : List (Fm PTm n)}

theorem log_differential_term_mul (p h F R S d U X Y W ω D s : PTm n)
    (hp : Γ ⊢[PRAAx] prime p) (hq : Γ ⊢[PRAAx] le two (pw p h))
    (hF : Γ ⊢[PRAAx] le one F) (hR : Γ ⊢[PRAAx] lt R (pw (pw p h) F))
    (root : let q := pw p h
      Γ ⊢[PRAAx] coeffPower q F R S X (pred (pw p two)) ≐ coeffScale q F p U)
    (low : Γ ⊢[PRAAx] jetVanish (pw p h) F (succ d) Y one)
    (van : Γ ⊢[PRAAx] jetVanish (pw p h) F (succ d) D one)
    (law : Γ ⊢[PRAAx] logDifferentialLaw p h F d W ω) :
    let q := pw p h
    let I := pred (pw p two)
    let N := succ d
    let Z := jetAct q F R S N X Y
    let mul := jetMul q F R S N
    Γ ⊢[PRAAx] mul (logDifferentialTerm p h F R S N U Y ω s) D ≐
      mul (jetAct q F R S N (entry W (s*I)) (jetPower q F R S N Z (s*I))) D := by
  let q := pw p h
  let I := pred (pw p two)
  ipra_cases (lt_or_le (s*I) d) as [live,late] with [hp,hq,hF,hR,root,low,van,law]
  · ipra_specialize law at s as row with [live] using [logDifferentialLaw,subst_coeffScale,pw,
      subst_eqb,subst_entry]
    have eq := log_differential_exact p h F R S U s _ _ hp hF row
    exact jet_mul_congr _ _ _ _ _ ((jet_act_congr _ _ _ _ _ eq (.eqRefl _)).eqTrans
      (jet_root_power_action q F R S (succ d) p I U X Y _ s hq hF hR root)) (.eqRefl _)
  · have z := jet_vanish_act q F R S (succ d) X Y one low
    exact (jet_act_power_mul_out _ _ _ _ _ _ _ _ _ low van late).eqTrans
      (jet_act_power_mul_out _ _ _ _ _ _ _ _ _ z van late).eqSymm

theorem log_differential_product (p h F R S d U X Y W ω D : PTm n)
    (hp : Γ ⊢[PRAAx] prime p) (hq : Γ ⊢[PRAAx] le two (pw p h))
    (hF : Γ ⊢[PRAAx] le one F) (hR : Γ ⊢[PRAAx] lt R (pw (pw p h) F))
    (root : let q := pw p h
      Γ ⊢[PRAAx] coeffPower q F R S X (pred (pw p two)) ≐ coeffScale q F p U)
    (low : Γ ⊢[PRAAx] jetVanish (pw p h) F (succ d) Y one)
    (van : Γ ⊢[PRAAx] jetVanish (pw p h) F (succ d) D one)
    (law : Γ ⊢[PRAAx] logDifferentialLaw p h F d W ω)
    (hi : Γ ⊢[PRAAx] le one (pred (pw p two)))
    (supp : Γ ⊢[PRAAx] congruenceSupport (pw p h) F (succ d) (pred (pw p two)) zero W) :
    let q := pw p h
    let N := succ d
    let Z := jetAct q F R S N X Y
    let mul := jetMul q F R S N
    Γ ⊢[PRAAx] mul (logDifferentialSum p h F R S N d U Y ω) D ≐
      mul (evalJet q F R S d N Z W) D := by
  have pos := le_trans Common.one_le_two hq
  have z := jet_vanish_act _ _ R S _ X _ _ low
  have sparse := eval_jet_sparse _ _ R S _ _ zero _ _ pos hi z supp
  refine Prf.eqTrans ?_ (jet_mul_congr _ _ _ _ _ sparse.eqSymm (.eqRefl _))
  refine jet_sum_mul_right_congr _ _ _ _ _ _ _ _ _ _ _ pos ?_
  ipra_enter [_hs] with [hp,hq,hF,hR,root,low,van,law] using [subst_prime,pw,subst_coeffPower,
    subst_coeffScale,subst_jetVanish,subst_logDifferentialLaw,subst_jetAct,subst_jetMul,
    subst_logSumData,subst_sparseData,subst_inst2]
  refine (jet_mul_congr _ _ _ _ _ (log_differential_at _ _ _ _ _ _ _ _ _ _) (.eqRefl _)).eqTrans ?_
  refine (log_differential_term_mul _ _ _ _ _ _ _ _ _ _ _ _ _ hp hq hF hR root low van law).eqTrans ?_
  refine jet_mul_congr _ _ _ _ _ ?_ (.eqRefl _)
  refine Prf.eqTrans ?_ (sparse_body_at _ _ _ _ _ _ _ _ _ _).eqSymm
  ipra_rw [zero_add] using [subst_jetAct,subst_jetPower,subst_entry]

#print axioms log_differential_term_mul
#print axioms log_differential_product

end LeanProofs.IPRA.Algebra.FiniteSeries
