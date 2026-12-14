import IPRADerivations.Algebra.FiniteSeries.RamifiedLogSums
import IPRADerivations.Algebra.FiniteSeries.JetEulerSumAction
import IPRADerivations.Algebra.FiniteSeries.JetEulerPower
import IPRADerivations.Algebra.FiniteSeries.SparseEvaluation

/-! # The inner logarithm after ramified rescaling

The single factor ρ restores p times the signed differential at
XY. Applying the identity before summation avoids division by ρ. -/

set_option autoImplicit false
set_option maxHeartbeats 2050000
set_option maxRecDepth 7400

namespace LeanProofs.IPRA.Algebra.FiniteSeries

open_ipra
open Coefficients
open LeanProofs.IPRA.AnalyticNumberTheory.Primes (prime)
open LeanProofs.IPRA.AnalyticNumberTheory.Fermat (subst_prime)
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry)

variable [Coefficients] {n : ℕ} {Γ : List (Fm PTm n)}

variable [ModularCoefficients]

theorem ramified_inner_term_euler (p h F R S N X ρ U V Y χ r : PTm n)
    (hp : Γ ⊢[PRAAx] prime p) (h3 : Γ ⊢[PRAAx] le (succ two) p)
    (hh : Γ ⊢[PRAAx] le one h) (hF : Γ ⊢[PRAAx] le one F)
    (hR : Γ ⊢[PRAAx] lt R (pw (pw p h) F))
    (root : Γ ⊢[PRAAx] coeffPower (pw p h) F R S ρ two ≐ coeffScale (pw p h) F p U)
    (base : Γ ⊢[PRAAx] coeffPower (pw p h) F R S X (pred p) ≐ ρ)
    (inv : let q := pw p h
      Γ ⊢[PRAAx] coeffMul q F R S U V ≐ coeffUnit q F R S) :
    let q := pw p h
    let E := jetEuler q F N
    let act := jetAct q F R S N
    let i := r*pred p
    let term := act (entry χ i) (jetPower q F R S N (act X Y) i)
    Γ ⊢[PRAAx] act ρ (E (ramifiedInnerTerm p h F R S N ρ U V Y χ r)) ≐
      jetMul q F R S N (jetScale q F N p term) (E Y) := by
  let q := pw p h
  let i := r*pred p
  have hq := le_trans hp.andE₁ (le_base_pw hh)
  have pos := le_trans Common.one_le_two hq
  have deg : Γ ⊢[PRAAx] one+i ≐ succ i := by ipra_ring
  have row := ramified_inner_row p h F R S ρ U V r (entry χ i) hp h3 hh hF hR root inv
  have c : Γ ⊢[PRAAx] coeffMul q F R S ρ
      (coeffScale q F (succ i) (ramifiedInner p h F R S ρ U V r (entry χ i))) ≐
      coeffScale q F p (coeffMul q F R S (coeffPower q F R S ρ r) (entry χ i)) := by
    refine Prf.eqTrans ?_ row
    ipra_rw [deg.eqSymm] using [subst_coeffMul,subst_coeffScale]
  refine (jet_act_congr _ _ _ _ _ (.eqRefl _) (jet_euler_congr _ _ _
    (jet_act_congr _ _ _ _ _ (.eqRefl _) (jet_power_congr _ _ _ _ _ (.eqRefl _) deg)))).eqTrans ?_
  refine (jet_act_congr _ _ _ _ _ (.eqRefl _) (jet_euler_monomial _ _ _ _ _ _ _ _ hq hF hR)).eqTrans ?_
  refine (jet_act_mul _ _ _ _ _ _ _ _ hq hF hR).eqSymm.eqTrans ?_
  refine jet_mul_congr _ _ _ _ _ ?_ (.eqRefl _)
  refine (jet_act_pair _ _ _ _ _ _ _ _ hq hF hR).eqTrans ?_
  refine (jet_act_congr _ _ _ _ _ c (.eqRefl _)).eqTrans ?_
  exact (jet_act_scaled_coeff _ _ _ _ _ _ _ _ pos).eqTrans
    (jet_scale_congr _ _ _ (.eqRefl _) (jet_period_rescale_act _ _ _ _ _ _ _ _ _ _ _ hq hF hR base))

theorem ramified_inner_euler (p h F R S d X ρ U V Y χ : PTm n)
    (hp : Γ ⊢[PRAAx] prime p) (h3 : Γ ⊢[PRAAx] le (succ two) p)
    (hh : Γ ⊢[PRAAx] le one h) (hF : Γ ⊢[PRAAx] le one F)
    (hR : Γ ⊢[PRAAx] lt R (pw (pw p h) F))
    (root : Γ ⊢[PRAAx] coeffPower (pw p h) F R S ρ two ≐ coeffScale (pw p h) F p U)
    (base : Γ ⊢[PRAAx] coeffPower (pw p h) F R S X (pred p) ≐ ρ)
    (inv : let q := pw p h
      Γ ⊢[PRAAx] coeffMul q F R S U V ≐ coeffUnit q F R S)
    (hi : Γ ⊢[PRAAx] le one (pred p))
    (low : let q := pw p h
      Γ ⊢[PRAAx] jetVanish q F (succ d) (jetAct q F R S (succ d) X Y) one)
    (supp : Γ ⊢[PRAAx] congruenceSupport (pw p h) F (succ d) (pred p) zero χ) :
    let q := pw p h
    let N := succ d
    let E := jetEuler q F N
    let act := jetAct q F R S N
    Γ ⊢[PRAAx] act ρ (E (ramifiedInnerSum p h F R S N d ρ U V Y χ)) ≐
      jetMul q F R S N (jetScale q F N p (evalJet q F R S d N (act X Y) χ)) (E Y) := by
  have pos := pw_one_le (le_trans Common.one_le_two hp.andE₁) h
  have sparse := eval_jet_sparse _ _ R S _ _ zero _ _ pos hi low supp
  refine Prf.eqTrans ?_ (jet_mul_congr _ _ _ _ _ (jet_scale_congr _ _ _ (.eqRefl _) sparse.eqSymm) (.eqRefl _))
  refine jet_sum_euler_act_scale_mul ramifiedInnerBody sparseBody _ _ _ _ _ _ _ _ _ _ _ pos ?_
  ipra_enter [_hi] with [hp,h3,hh,hF,hR,root,base,inv] using [subst_prime,pw,subst_coeffPower,
    subst_coeffScale,subst_coeffMul,subst_coeffUnit,subst_jetEuler,subst_jetAct,subst_jetMul,
    subst_jetScale,subst_ramifiedSumData,subst_sparseData,subst_inst2]
  refine (jet_act_congr _ _ _ _ _ (.eqRefl _) (jet_euler_congr _ _ _
    (ramified_inner_at _ _ _ _ _ _ _ _ _ _ _ _))).eqTrans ?_
  refine (ramified_inner_term_euler _ _ _ _ _ _ _ _ _ _ _ _ _ hp h3 hh hF hR root base inv).eqTrans ?_
  refine jet_mul_congr _ _ _ _ _ (jet_scale_congr _ _ _ (.eqRefl _) ?_) (.eqRefl _)
  refine Prf.eqTrans ?_ (sparse_body_at _ _ _ _ _ _ _ _ _ _).eqSymm
  ipra_rw [zero_add] using [subst_jetAct,subst_jetPower,subst_entry]

#print axioms ramified_inner_term_euler
#print axioms ramified_inner_euler

end LeanProofs.IPRA.Algebra.FiniteSeries
