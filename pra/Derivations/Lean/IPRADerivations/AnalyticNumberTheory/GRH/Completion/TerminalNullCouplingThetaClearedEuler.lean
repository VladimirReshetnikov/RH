import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullCouplingThetaOrderEuler
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullCouplingThetaClearedOrder
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullCouplingThetaTwistSource

/-! # Euler equations for a cleared exponential and its inverse

Apply the order derivative after the quadratic offset dilation.
Negating the original argument negates the logarithmic derivative
at the same precision. -/

set_option autoImplicit false
set_option maxHeartbeats 1950000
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

def clearedDerivative (p k F R S X d L A : PTm n) :=
  orderDerivative p k F R S X d L (offsetDilation (pw p k) F d L p two A)
ipra_subst clearedDerivative [subst_orderDerivative,subst_offsetDilation,pw]

theorem cleared_derivative_scale (p k F R S X d L A c : PTm n)
    (hq : Γ ⊢[PRAAx] le one (pw p k)) (hF : Γ ⊢[PRAAx] le one F) :
    let q := pw p k
    let N := wordLength d L
    let D := clearedDerivative p k F R S X d L
    Γ ⊢[PRAAx] D (jetScale q F N c A) ≐ jetScale q F N c (D A) := by
  refine (jet_scale_congr _ _ _ (.eqRefl _) (jet_act_congr _ _ _ _ _ (.eqRefl _)
    ((word_euler_congr _ _ _ _ (degree_weights_scale _ _ _ _ _ _ _ _ hq)).eqTrans
      (word_euler_scale _ _ _ _ _ _ hq)))).eqTrans ?_
  refine (jet_scale_congr _ _ _ (.eqRefl _) (jet_act_scale _ _ _ _ _ _ _ _ hq hF)).eqTrans ?_
  exact jet_scale_product_congr _ _ _ _ _ _ _ _ hq (congrAp2 remF (mul_comm _ _) (.eqRefl _))

theorem log_euler_cleared_exp (p k F R S X d L A : PTm n)
    (hp : Γ ⊢[PRAAx] prime p) (hq : Γ ⊢[PRAAx] le two (pw p k))
    (hF : Γ ⊢[PRAAx] le one F) (hR : Γ ⊢[PRAAx] lt R (pw (pw p k) F))
    (supp : Γ ⊢[PRAAx] jetSupport wordMask (pairT d L) (pw p k) F (wordLength d L) A)
    (low : Γ ⊢[PRAAx] jetVanish (pw p k) F (wordLength d L) A (FiniteSeries.wordBlock d L * two)) :
    Γ ⊢[PRAAx] logEuler (pw p k) F R S d L (clearedExp p k F R S X d L A (quo d two))
      (clearedDerivative p k F R S X d L A) := by
  have eq := cleared_order p k F R S X d L A (quo d two) hp hq hF hR supp low
  ipra_rw [eq] using [subst_logEuler]
  exact log_euler_order_exp _ _ _ _ _ _ _ _ _ _ _ hp hq hF hR
    (offset_dilation_support _ _ _ _ _ _ _ supp)
    (offset_dilation_vanish _ _ _ _ _ _ _ _ low) (word_half_cutoff _ _).andE₂

theorem log_euler_inverse (p k F R S X d L A : PTm n)
    (hp : Γ ⊢[PRAAx] prime p) (hq : Γ ⊢[PRAAx] le two (pw p k))
    (hF : Γ ⊢[PRAAx] le one F) (hR : Γ ⊢[PRAAx] lt R (pw (pw p k) F))
    (supp : Γ ⊢[PRAAx] jetSupport wordMask (pairT d L) (pw p k) F (wordLength d L) A)
    (low : Γ ⊢[PRAAx] jetVanish (pw p k) F (wordLength d L) A (FiniteSeries.wordBlock d L * two)) :
    let q := pw p k
    Γ ⊢[PRAAx] logEuler q F R S d L (inverseCorrection p k F R S X d L A)
      (jetScale q F (wordLength d L) (pred q) (clearedDerivative p k F R S X d L A)) := by
  refine (log_euler_cleared_exp _ _ _ _ _ _ _ _ _ hp hq hF hR
    (jet_support_scale _ _ _ _ _ _ _ supp) (jet_vanish_scale _ _ _ _ _ _ low)).eqTrans ?_
  exact jet_mul_congr _ _ _ _ _ (.eqRefl _)
    (cleared_derivative_scale _ _ _ _ _ _ _ _ _ _ (le_trans Common.one_le_two hq) hF)

#print axioms cleared_derivative_scale
#print axioms log_euler_cleared_exp
#print axioms log_euler_inverse

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.LiftSubst.Theta
