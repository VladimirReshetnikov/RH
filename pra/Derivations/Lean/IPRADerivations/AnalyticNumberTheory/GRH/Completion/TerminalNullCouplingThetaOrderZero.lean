import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullCouplingThetaOrderExp
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullCouplingThetaWeightUnit
import IPRADerivations.Algebra.FiniteSeries.UnitSum
import IPRADerivations.Algebra.FiniteSeries.FrobeniusSum

/-! At zero argument exactly the order-zero summand survives. -/

set_option autoImplicit false
set_option maxHeartbeats 1600000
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

theorem jet_main_initial (p k F R S X N A : PTm n)
    (hp : Γ ⊢[PRAAx] prime p) (hq : Γ ⊢[PRAAx] le two (pw p k))
    (hF : Γ ⊢[PRAAx] le one F) (hR : Γ ⊢[PRAAx] lt R (pw (pw p k) F)) :
    Γ ⊢[PRAAx] jetMainTerm p k F R S X (zero+zero) N A zero ≐ jetUnit (pw p k) F R S N := by
  unfold jetMainTerm jetPiece
  dsimp only
  ipra_rw [add_zero,mul_zero] using [subst_jetScale,subst_weight,subst_jetAct,subst_monicPower]
  refine (jet_scale_congr _ _ _ (weight_unit _ _ hp hq) ?_).eqTrans (jet_unit_one _ _ _ _ _ hq hF hR)
  refine (jet_act_congr _ _ _ _ _ (monic_power_zero _ _ _ _ _) (jet_power_zero _ _ _ _ _ _)).eqTrans ?_
  exact jet_act_unit_square _ _ _ _ _ hq hF hR

theorem jet_main_zero_arg (p k F R S X d N i : PTm n)
    (hq : Γ ⊢[PRAAx] le one (pw p k)) (hi : Γ ⊢[PRAAx] le one i) :
    Γ ⊢[PRAAx] jetMainTerm p k F R S X d N (jetZero (pw p k) F N) i ≐ jetZero (pw p k) F N := by
  refine (jet_scale_congr _ _ _ (.eqRefl _) ?_).eqTrans (jet_scale_zero_series _ _ _ _)
  refine (jet_act_congr _ _ _ _ _ (.eqRefl _) (jet_zero_power _ _ _ _ _ _ hi)).eqTrans ?_
  exact jet_act_zero_series _ _ _ _ _ _ hq

theorem order_exp_zero (p k F R S X N m : PTm n)
    (hp : Γ ⊢[PRAAx] prime p) (hq : Γ ⊢[PRAAx] le two (pw p k))
    (hF : Γ ⊢[PRAAx] le one F) (hR : Γ ⊢[PRAAx] lt R (pw (pw p k) F)) :
    Γ ⊢[PRAAx] orderExp p k F R S X N (jetZero (pw p k) F N) m ≐ jetUnit (pw p k) F R S N := by
  refine jet_sum_unit _ _ _ _ _ _ _ _ hq hF hR ?_ ?_
  · exact (order_exp_at _ _ _ _ _ _ _ _ _).eqTrans (jet_main_initial _ _ _ _ _ _ _ _ hp hq hF hR)
  · ipra_enter [hi,_hm] with [hq] using [subst_jetMainData,subst_jetZero,pw]
    exact (order_exp_at _ _ _ _ _ _ _ _ _).eqTrans
      (jet_main_zero_arg _ _ _ _ _ _ _ _ _ (le_trans Common.one_le_two hq) hi)

#print axioms jet_main_initial
#print axioms jet_main_zero_arg
#print axioms order_exp_zero

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.LiftSubst.Theta
