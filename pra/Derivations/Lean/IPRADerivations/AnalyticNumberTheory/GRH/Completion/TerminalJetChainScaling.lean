import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalJetChainBlock

/-! Scaling each matrix row by c to its own charge scales an entire
kernel coefficient by c to the charge of its direction monomial. -/

set_option autoImplicit false
set_option maxHeartbeats 1450000
set_option maxRecDepth 7800

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalJetChain

open_ipra
open LeanProofs.IPRA.Analysis
open RationalArithmetic (multiply subst_multiply)
open RationalAlgebra (multiply_congr multiply_associative multiply_commutative)
open RationalFiniteSum (sum subst_sum)
open RationalFiniteFubini (row column subst_row subst_column)
open RationalScalarPowerGaussianEmbedding (power subst_power)
open RationalSumLinearity (scaled_term sum_homogeneous)
open TerminalJetExponential (multiply_zero_right)

variable {n : ℕ} {Γ : List (Fm PTm n)}

theorem selected_scale (M M' C c A B a b v w : PTm n)
    (hb : Γ ⊢[PRAAx] b ≐ succ (PTm.pred b))
    (h : Γ ⊢[PRAAx] charged M M' C b c (a*b)) :
    Γ ⊢[PRAAx] selected M' A B a b v w ≐
      multiply (power c (charge C A a)) (selected M A B a b v w) := by
  have test := margin_cases (Γ := Γ) (oB table) A (pairT b (data b v w)) a
  have either : Γ ⊢[PRAAx] accepts A B a b v w ⋎ neg (accepts A B a b v w) := by
    ipra_cases test as [no,yes]
    · refine .orI₂ (.impI ?_)
      exact succ_ne_zero (a := zero) (((margin_test (oB table) A (pairT b (data b v w)) a).iffMpr Prf.hyp0.andE₁).eqSymm.eqTrans no.wk)
    · ipra_cases (margin_cases (pB table) B (pairT a (data b v w)) b) as [no,ok] with [yes]
      · refine .orI₂ (.impI ?_)
        exact succ_ne_zero (a := zero) (((margin_test (pB table) B (pairT a (data b v w)) b).iffMpr Prf.hyp0.andE₂).eqSymm.eqTrans no.wk)
      · exact .orI₁ (.andI ((margin_test _ _ _ _).iffMp yes) ((margin_test _ _ _ _).iffMp ok))
  ipra_cases either as [yes,no] with [hb,h]
  · refine (selected_at _ _ _ _ _ _ _ yes).eqTrans ((weight_charge _ _ _ _ _ _ _ _ h).eqTrans ?_)
    exact multiply_congr (congrAp2 _ (charge_total _ _ _ _ _ _ _ hb yes) (.eqRefl _))
      (selected_at _ _ _ _ _ _ _ yes).eqSymm
  · exact (selected_zero _ _ _ _ _ _ _ no).eqTrans
      ((multiply_congr (.eqRefl _) (selected_zero _ _ _ _ _ _ _ no)).eqTrans (multiply_zero_right _)).eqSymm

theorem kernel_scale (M M' C c A B a b v : PTm n)
    (hb : Γ ⊢[PRAAx] b ≐ succ (PTm.pred b))
    (h : Γ ⊢[PRAAx] charged M M' C b c (a*b)) :
    Γ ⊢[PRAAx] kernel M' A B a b v ≐ multiply (power c (charge C A a)) (kernel M A B a b v) := by
  refine Prf.eqTrans ?_ (sum_homogeneous _ _ _ _)
  refine sum_eq _ _ _ _ _ ?_
  ipra_enter [_hi] with [hb,h] using [subst_charged,subst_parameters,subst_power,subst_charge,subst_pairT,PTm.subst_pred]
  refine (body_at _ _ _ _ _ _ _).eqTrans ((selected_scale _ _ _ _ _ _ _ _ _ _ hb h).eqTrans ?_)
  exact (multiply_congr (.eqRefl _) (body_at _ _ _ _ _ _ _).eqSymm).eqTrans
    (scaled_term _ _ _ _).eqSymm

#print axioms selected_scale
#print axioms kernel_scale

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalJetChain
