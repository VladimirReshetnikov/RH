import IPRADerivations.Algebra.FiniteSeries.RamifiedDifferentialLaw
import IPRADerivations.Algebra.FiniteSeries.JetEulerSumAction
import IPRADerivations.Algebra.FiniteSeries.SparseEvaluation
import IPRADerivations.Algebra.FiniteSeries.RightProductCongruence

/-! # Evaluate the inverse differential at XY in the ramified case

The coefficient law is only needed at sI < d. Multiplication
by a series with zero constant coefficient takes care of every
other summand. -/

set_option autoImplicit false
set_option maxHeartbeats 1850000
set_option maxRecDepth 7400

namespace LeanProofs.IPRA.Algebra.FiniteSeries

open_ipra
open Coefficients
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry)

variable [Coefficients] {n : ℕ} {Γ : List (Fm PTm n)}

theorem ramified_differential_term_mul (p h F R S d ρ X Y W ω D s : PTm n)
    (hq : Γ ⊢[PRAAx] le two (pw p h))
    (hF : Γ ⊢[PRAAx] le one F) (hR : Γ ⊢[PRAAx] lt R (pw (pw p h) F))
    (base : Γ ⊢[PRAAx] coeffPower (pw p h) F R S X (pred p) ≐ ρ)
    (low : Γ ⊢[PRAAx] jetVanish (pw p h) F (succ d) Y one)
    (van : Γ ⊢[PRAAx] jetVanish (pw p h) F (succ d) D one)
    (law : Γ ⊢[PRAAx] ramifiedDifferentialLaw (pw p h) F R S d (pred p) ρ W ω) :
    let q := pw p h
    let I := pred p
    let N := succ d
    let Z := jetAct q F R S N X Y
    let mul := jetMul q F R S N
    Γ ⊢[PRAAx] mul (ramifiedDifferentialTerm p h F R S N ρ Y ω s) D ≐
      mul (jetAct q F R S N (entry W (s*I)) (jetPower q F R S N Z (s*I))) D := by
  let q := pw p h
  let I := pred p
  ipra_cases (lt_or_le (s*I) d) as [live,late] with [hq,hF,hR,base,low,van,law]
  · have eq := ramified_differential_exact p h F R S d I ρ W ω s law live
    exact jet_mul_congr _ _ _ _ _ ((jet_act_congr _ _ _ _ _ eq (.eqRefl _)).eqTrans
      (jet_period_rescale_act q F R S (succ d) I X ρ Y _ s hq hF hR base)) (.eqRefl _)
  · have z := jet_vanish_act q F R S (succ d) X Y one low
    exact (jet_act_power_mul_out _ _ _ _ _ _ _ _ _ low van late).eqTrans
      (jet_act_power_mul_out _ _ _ _ _ _ _ _ _ z van late).eqSymm

theorem ramified_differential_product (p h F R S d ρ X Y W ω D : PTm n)
    (hq : Γ ⊢[PRAAx] le two (pw p h))
    (hF : Γ ⊢[PRAAx] le one F) (hR : Γ ⊢[PRAAx] lt R (pw (pw p h) F))
    (base : Γ ⊢[PRAAx] coeffPower (pw p h) F R S X (pred p) ≐ ρ)
    (low : Γ ⊢[PRAAx] jetVanish (pw p h) F (succ d) Y one)
    (van : Γ ⊢[PRAAx] jetVanish (pw p h) F (succ d) D one)
    (law : Γ ⊢[PRAAx] ramifiedDifferentialLaw (pw p h) F R S d (pred p) ρ W ω)
    (hi : Γ ⊢[PRAAx] le one (pred p))
    (supp : Γ ⊢[PRAAx] congruenceSupport (pw p h) F (succ d) (pred p) zero W) :
    let q := pw p h
    let N := succ d
    let Z := jetAct q F R S N X Y
    let mul := jetMul q F R S N
    Γ ⊢[PRAAx] mul (ramifiedDifferentialSum p h F R S N d ρ Y ω) D ≐
      mul (evalJet q F R S d N Z W) D := by
  have pos := le_trans Common.one_le_two hq
  have z := jet_vanish_act _ _ R S _ X _ _ low
  have sparse := eval_jet_sparse _ _ R S _ _ zero _ _ pos hi z supp
  refine Prf.eqTrans ?_ (jet_mul_congr _ _ _ _ _ sparse.eqSymm (.eqRefl _))
  refine jet_sum_mul_right_congr _ _ _ _ _ _ _ _ _ _ _ pos ?_
  ipra_enter [_hs] with [hq,hF,hR,base,low,van,law] using [pw,subst_coeffPower,
    subst_jetVanish,subst_ramifiedDifferentialLaw,subst_jetAct,subst_jetMul,
    subst_logSumData,subst_sparseData,subst_inst2]
  refine (jet_mul_congr _ _ _ _ _ (ramified_differential_at _ _ _ _ _ _ _ _ _ _) (.eqRefl _)).eqTrans ?_
  refine (ramified_differential_term_mul _ _ _ _ _ _ _ _ _ _ _ _ _ hq hF hR base low van law).eqTrans ?_
  refine jet_mul_congr _ _ _ _ _ ?_ (.eqRefl _)
  refine Prf.eqTrans ?_ (sparse_body_at _ _ _ _ _ _ _ _ _ _).eqSymm
  ipra_rw [zero_add] using [subst_jetAct,subst_jetPower,subst_entry]

#print axioms ramified_differential_term_mul
#print axioms ramified_differential_product

end LeanProofs.IPRA.Algebra.FiniteSeries
