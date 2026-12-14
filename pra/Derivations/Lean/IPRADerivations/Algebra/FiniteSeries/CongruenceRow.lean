import IPRADerivations.Algebra.FiniteSeries.RescaleTangent
import IPRADerivations.Algebra.FiniteSeries.EvaluationLeading
import IPRADerivations.Algebra.FiniteSeries.MonomialOrder
import IPRADerivations.Algebra.FiniteSeries.VanishingSums

/-! # The first nonlinear coefficient of a rescaling identity

After selection in the class of one modulo I, the outer polynomial
has one linear term, a term of degree I + 1, and a tail of order
at least 2I + 1. At degree I + 1 the first nonlinear term contributes
its coefficient times the corresponding power of the tangent. -/

set_option autoImplicit false
set_option maxHeartbeats 1450000
set_option maxRecDepth 7400

namespace LeanProofs.IPRA.Algebra.FiniteSeries

open_ipra
open Coefficients
open LeanProofs.IPRA.Foundations.MasterCertificate (entry)
open LeanProofs.IPRA.Foundations.SequenceComposition (entry_congr)

variable [Coefficients] {n : ℕ} {Γ : List (Fm PTm n)}

theorem congruence_rescale_row (q F R S p d N I P T g : PTm n)
    (hq : Γ ⊢[PRAAx] le two q) (hF : Γ ⊢[PRAAx] le one F) (hR : Γ ⊢[PRAAx] lt R (pw q F))
    (hd : Γ ⊢[PRAAx] le one d) (hi : Γ ⊢[PRAAx] lt one N) (width : Γ ⊢[PRAAx] le two I)
    (low : Γ ⊢[PRAAx] jetVanish q F N T one)
    (tan : Γ ⊢[PRAAx] entry T one ≐ coeffScale q F p (coeffUnit q F R S))
    (div : Γ ⊢[PRAAx] jetDivisible q F p N T)
    (supp : Γ ⊢[PRAAx] congruenceSupport q F N I one T)
    (eq : Γ ⊢[PRAAx] jetRescale q F R S N P T ≐ evalJet q F R S d N T g)
    (hm : Γ ⊢[PRAAx] le (succ I) d) (hn : Γ ⊢[PRAAx] lt (succ I) N)
    (fixedP : Γ ⊢[PRAAx] coeffMul q F R S P (coeffUnit q F R S) ≐ P) :
    Γ ⊢[PRAAx] entry (jetRescale q F R S N P T) (succ I) ≐
      coeffAdd q F (coeffMul q F R S (entry g (succ I)) (coeffPower q F R S (entry T one) (succ I)))
        (coeffMul q F R S P (entry T (succ I))) := by
  have pos := le_trans Common.one_le_two hq
  have split := congruence_rescale_divisible q F R S p d N I P T g (entry g (succ I))
    hq hF hR hd hi width low tan div supp (.impI (.eqRefl _)) eq
  have gap : Γ ⊢[PRAAx] lt (succ I) (I + succ I) :=
    le_congr (by ipra_ring) (.eqRefl _) (add_le_add_right (succ I) (le_trans Common.one_le_two width))
  have tail := congruence_tail_vanish (Γ := Γ) q F (succ d) I g
  have start := jet_vanish_add _ _ _ _ _ _
    (jet_monomial_vanish q F (succ d) (succ I) (entry g (succ I)))
    (jet_vanish_weaken _ _ _ _ _ _ tail (le_of_lt gap))
  have live := Common.lt_succ_of_le hm
  have lead := (jet_add_at q F _ _ _ _ live).eqTrans
    (sum_congr _ _ (jet_monomial_hit q F _ _ (entry g (succ I)) _ live (.eqRefl _))
      (jet_vanish_at _ _ _ _ _ _ tail live gap))
  refine (entry_congr (split.eqTrans (eval_jet_add _ _ _ _ _ _ _ _ _ pos)) (.eqRefl _)).eqTrans ?_
  refine (jet_add_at _ _ _ _ _ _ hn).eqTrans (sum_congr _ _ ?_ ?_)
  · refine (eval_jet_leading_power _ _ _ _ _ _ _ _ _ pos low start hm hn).eqTrans ?_
    refine (mul_pair_congr _ _ _ _ lead (.eqRefl _)).eqTrans ((add_mul_vec _ _ _ _ _ _ _ pos).eqTrans ?_)
    refine (add_comm_vec _ _ _ _).eqTrans ?_
    exact (sum_congr _ _ (empty_left_product _ _ _ _ _) (.eqRefl _)).eqTrans (zero_add_product _ _ _ _ _ _ pos)
  · exact (entry_congr (eval_jet_linear_term _ _ _ _ _ _ _ _ hq hF hR hd fixedP) (.eqRefl _)).eqTrans
      (jet_act_at _ _ _ _ _ _ _ _ hn)

#print axioms congruence_rescale_row

end LeanProofs.IPRA.Algebra.FiniteSeries
