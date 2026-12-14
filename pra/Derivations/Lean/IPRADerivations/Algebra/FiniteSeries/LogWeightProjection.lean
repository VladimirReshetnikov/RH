import IPRADerivations.Algebra.FiniteSeries.LogWeightSums
import IPRADerivations.Algebra.FiniteSeries.JetMapInitial
import IPRADerivations.Algebra.FiniteSeries.JetMapScale
import IPRADerivations.Algebra.FiniteSeries.CoefficientActionSum

/-! # Reduction of the second logarithmic integral

Every positive index in the flattened rectangle represents a pair
(r,s) with r+s positive. The corresponding outer coefficient carries
a factor p, so only the first action survives reduction modulo p. -/

set_option autoImplicit false
set_option maxHeartbeats 1550000
set_option maxRecDepth 7400

namespace LeanProofs.IPRA.Algebra.FiniteSeries

open_ipra
open Coefficients
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry)
open LeanProofs.IPRA.DiophantineNumberTheory.Coprime (dvd_self')

variable [Coefficients] {n : ℕ} {Γ : List (Fm PTm n)}

omit [Coefficients] in
private theorem positive_pair (i d : PTm n) :
    Γ ⊢[PRAAx] le one (quo (succ i) (succ d) + rem (succ i) (succ d)) := by
  have div := (div_mod (Γ := Γ) (succ i) d).andE₁
  ipra_cases (zero_or_succ (quo (succ i) (succ d) + rem (succ i) (succ d))) as [z,s] with [div]
  · ipra_rw [Common.add_eq_zero_left z,Common.add_eq_zero_right z,mul_zero,add_zero] at div
    exact .botE _ (succ_ne_zero div)
  · exact Common.one_le_of_pos s

theorem log_outer_at_zero (p h D R S N d U Y χ ω : PTm n) :
    let q := pw p h
    let C := logOuter p h D R S U zero zero (entry χ (pred p)) (entry ω zero)
    Γ ⊢[PRAAx] inst2 logOuterBody zero (logOuterData p h D R S N d U Y χ ω) ≐
      jetAct q D R S N C (jetPower q D R S N Y (succ p)) := by
  refine (log_outer_at _ _ _ _ _ _ _ _ _ _ _ _).eqTrans ?_
  ipra_rw [quo_zero,rem_zero] using [subst_logOuterTerm]
  dsimp only [logOuterTerm]
  ipra_rw [add_zero,zero_mul,add_zero,add_zero] using [subst_jetAct,subst_logOuter,subst_jetPower,subst_entry]

variable [ModularCoefficients]

theorem jet_map_log_outer_high (f : PTm 2) (p h D I R S r s x N U Y χ ω a b : PTm n)
    (hp : Γ ⊢[PRAAx] le one p) (hom : Γ ⊢[PRAAx] coeffHom f (pw p h) D R S p I r s x)
    (scale : Γ ⊢[PRAAx] homScale f (pw p h) D p I x p p) (high : Γ ⊢[PRAAx] le one (a+b)) :
    Γ ⊢[PRAAx] jetMap f N x (logOuterTerm p h D R S N U Y χ ω a b) ≐ jetZero p I N := by
  refine (jet_map_act _ _ _ _ _ _ _ _ _ _ _ _ _ hom).eqTrans ?_
  refine (jet_act_congr _ _ _ _ _ ?_ (.eqRefl _)).eqTrans (jet_act_coeff_zero _ _ _ _ _ _)
  refine (congrInst2 f (log_outer_high _ _ _ _ _ _ _ _ _ _ high) (.eqRefl _)).eqTrans ?_
  exact (coeff_map_scale _ _ _ _ _ _ _ _ _ scale).eqTrans
    (ModularCoefficients.coeff_scale_dvd _ _ _ _ hp (dvd_self' (Common.pos_of_one_le hp)))

theorem jet_map_log_outer_sum (f : PTm 2) (p h D I R S r s x N d U Y χ ω : PTm n)
    (hp : Γ ⊢[PRAAx] le one p) (hom : Γ ⊢[PRAAx] coeffHom f (pw p h) D R S p I r s x)
    (scale : Γ ⊢[PRAAx] homScale f (pw p h) D p I x p p) :
    let C := logOuter p h D R S U zero zero (entry χ (pred p)) (entry ω zero)
    Γ ⊢[PRAAx] jetMap f N x (logOuterSum p h D R S N d U Y χ ω) ≐
      jetAct p I r s N (inst2 f C x) (jetPower p I r s N (jetMap f N x Y) (succ p)) := by
  dsimp only [logOuterSum]
  ipra_rw [mul_succ (succ d) d,add_succ] using [subst_jetMap,subst_jetSum]
  refine jet_map_sum_first_act f logOuterBody _ _ _ _ _ _ _ _ _ _ _ _ _ _ hp hom ?_ ?_
  · refine (jet_map_congr _ _ _ (log_outer_at_zero _ _ _ _ _ _ _ _ _ _ _)).eqTrans ?_
    refine (jet_map_act _ _ _ _ _ _ _ _ _ _ _ _ _ hom).eqTrans ?_
    exact jet_act_congr _ _ _ _ _ (.eqRefl _) (jet_map_power _ _ _ _ _ _ _ _ _ _ _ _ _ hom)
  · ipra_enter [_hi] with [hp,hom,scale] using [subst_jetMap,subst_jetZero,subst_logOuterData,
      subst_coeffHom,subst_homScale,pw]
    refine (jet_map_congr _ _ _ (log_outer_at _ _ _ _ _ _ _ _ _ _ _ _)).eqTrans ?_
    exact jet_map_log_outer_high _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hp hom scale (positive_pair _ _)

#print axioms log_outer_at_zero
#print axioms jet_map_log_outer_high
#print axioms jet_map_log_outer_sum

end LeanProofs.IPRA.Algebra.FiniteSeries
