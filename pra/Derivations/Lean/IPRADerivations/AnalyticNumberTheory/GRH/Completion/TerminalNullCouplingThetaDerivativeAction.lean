import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullCouplingThetaClearedEuler
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullCouplingThetaFactorialWeight
import IPRADerivations.Algebra.FiniteSeries.ScaleResidue

/-! # Identify the coefficient action in the cleared derivative

At the first exponential order the cleared weight reduces to p.
Only the power X^(p+1) and the quadratic offset dilation remain. -/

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
open LeanProofs.IPRA.Analysis.Products (fact)

variable {n : ℕ} {Γ : List (Fm PTm n)}

theorem derivative_weight_one (p k : PTm n) (hp : Γ ⊢[PRAAx] prime p) :
    Γ ⊢[PRAAx] rem (weight p k (one+one) one) (pw p k) ≐ rem p (pw p k) := by
  have f : Γ ⊢[PRAAx] fact one ≐ one :=
    (fact_succ zero zero).eqTrans ((Common.mul_one_right _).eqTrans (fact_zero zero))
  have prod := (congrMul (.eqRefl (weight p k (one+one) one)) f).eqTrans (Common.mul_one_right _)
  exact (congrAp2 remF prod.eqSymm (.eqRefl _)).eqTrans
    ((weight_factorial p k one hp).eqTrans (congrAp2 remF (pw_one _) (.eqRefl _)))

theorem order_derivative_eq (p k F R S X d L A : PTm n) (hp : Γ ⊢[PRAAx] prime p) :
    let q := pw p k
    let N := wordLength d L
    Γ ⊢[PRAAx] orderDerivative p k F R S X d L A ≐
      jetScale q F N p (jetAct q F R S N (monicPower q F R S X (p+one)) (wordEuler q F d L A)) := by
  have pos := pw_one_le (le_trans Common.one_le_two hp.andE₁) k
  refine (jet_scale_residue _ _ _ _ _ _ pos (derivative_weight_one p k hp)).eqTrans ?_
  refine jet_scale_congr _ _ _ (.eqRefl _) (jet_act_congr _ _ _ _ _ ?_ (.eqRefl _))
  ipra_rw [Common.mul_one_right] using [subst_monicPower]

theorem cleared_derivative_at (p k F R S X d L A i : PTm n)
    (hp : Γ ⊢[PRAAx] prime p) (hF : Γ ⊢[PRAAx] le one F)
    (hi : Γ ⊢[PRAAx] lt i (wordLength d L)) :
    let q := pw p k
    let j := quo i (FiniteSeries.wordBlock d L)
    Γ ⊢[PRAAx] entry (clearedDerivative p k F R S X d L A) i ≐
      coeffScale q F (p * (j * pw p (monus j two)))
        (coeffMul q F R S (monicPower q F R S X (p+one)) (entry A i)) := by
  have pos := pw_one_le (le_trans Common.one_le_two hp.andE₁) k
  refine (entry_congr (order_derivative_eq _ _ _ _ _ _ _ _ _ hp) (.eqRefl _)).eqTrans ?_
  refine (jet_scale_at _ _ _ _ _ _ hi).eqTrans (Prf.eqTrans ?_ (scale_mul _ _ _ _ _ pos))
  refine scalar_right_congr _ _ _ (Prf.eqTrans ?_ (scale_mul _ _ _ _ _ pos))
  refine (jet_act_at _ _ _ _ _ _ _ _ hi).eqTrans ?_
  refine (mul_pair_congr _ _ _ _ (.eqRefl _) (word_euler_at _ _ _ _ _ _ hi)).eqTrans ?_
  refine (coeff_scalar_right _ _ _ _ _ _ _ pos hF).eqTrans (scalar_right_congr _ _ _ ?_)
  exact (mul_pair_congr _ _ _ _ (.eqRefl _) (offset_dilation_at _ _ _ _ _ _ _ _ hi)).eqTrans
    (coeff_scalar_right _ _ _ _ _ _ _ pos hF)

#print axioms derivative_weight_one
#print axioms order_derivative_eq
#print axioms cleared_derivative_at

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.LiftSubst.Theta
