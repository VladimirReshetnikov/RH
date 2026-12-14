import IPRADerivations.Algebra.FiniteSeries.CartesianSums
import IPRADerivations.Algebra.FiniteSeries.EulerProduct
import IPRADerivations.Algebra.FiniteSeries.FrobeniusScale
import IPRADerivations.Algebra.FiniteSeries.ProductNormalization
import IPRADerivations.Algebra.FiniteSeries.SupportPower

/-! # Euler differentiation of a positive power

Keeping the factor A^0 in the first step allows the argument itself
to be an unreduced series code. -/

set_option autoImplicit false
set_option maxHeartbeats 1600000
set_option maxRecDepth 7400

namespace LeanProofs.IPRA.Algebra.FiniteSeries

open_ipra

variable [Coefficients] [ModularCoefficients] {n : ℕ} {Γ : List (Fm PTm n)}

theorem word_euler_power_succ (q F R S d L A i : PTm n)
    (hq : Γ ⊢[PRAAx] le two q) (hF : Γ ⊢[PRAAx] le one F) (hR : Γ ⊢[PRAAx] lt R (pw q F))
    (hA : Γ ⊢[PRAAx] jetSupport wordMask (pairT d L) q F (wordLength d L) A) :
    let N := wordLength d L
    let E := wordEuler q F d L
    Γ ⊢[PRAAx] E (jetPower q F R S N A (succ i)) ≐
      jetScale q F N (succ i) (jetMul q F R S N (jetPower q F R S N A i) (E A)) := by
  dsimp only
  have pos := le_trans Common.one_le_two hq
  ipra_induct i using [subst_wordEuler,subst_wordLength,subst_jetPower,subst_jetScale,subst_jetMul]
  · refine (word_euler_congr _ _ _ _ (jet_power_succ _ _ _ _ _ _ _)).eqTrans ?_
    refine (word_euler_mul _ _ _ _ _ _ _ _ pos hF
      (jet_support_power _ _ _ _ _ _ _ _ _ (word_mask_zero _ _) (word_support_closed _ _) hA) hA).eqTrans ?_
    refine (jet_add_congr _ _ _ ?_ (.eqRefl _)).eqTrans ((jet_zero_add_mul _ _ _ _ _ _ _ pos).eqTrans
      (jet_scale_one_product _ _ _ _ _ _ _ pos).eqSymm)
    refine (jet_mul_congr _ _ _ _ _ ?_ (.eqRefl _)).eqTrans (jet_zero_mul _ _ _ _ _ _)
    exact (word_euler_congr _ _ _ _ (jet_power_zero _ _ _ _ _ _)).eqTrans (word_euler_unit _ _ _ _ _ _ pos)
  · ipra_step [ih] with [hq,hF,hR,pos,hA] using [subst_wordEuler,subst_wordLength,
      subst_jetPower,subst_jetScale,subst_jetMul,subst_jetSupport,pw]
    refine (word_euler_congr _ _ _ _ (jet_power_succ _ _ _ _ _ _ _)).eqTrans ?_
    refine (word_euler_mul _ _ _ _ _ _ _ _ pos hF
      (jet_support_power _ _ _ _ _ _ _ _ _ (word_mask_zero _ _) (word_support_closed _ _) hA) hA).eqTrans ?_
    refine Prf.eqTrans ?_ (jet_scale_succ _ _ _ _ _ pos).eqSymm
    refine jet_add_congr _ _ _ ?_ (jet_scale_one_product _ _ _ _ _ _ _ pos).eqSymm
    refine (jet_mul_congr _ _ _ _ _ ih (.eqRefl _)).eqTrans ?_
    refine (jet_scale_mul _ _ _ _ _ _ _ _ pos).eqTrans (jet_scale_congr _ _ _ (.eqRefl _) ?_)
    refine (jet_mul_assoc _ _ _ _ _ _ _ _ hq hF hR).eqTrans ?_
    refine (jet_mul_congr _ _ _ _ _ (.eqRefl _) (jet_mul_comm _ _ _ _ _ _ _ pos hF)).eqTrans ?_
    exact (jet_mul_assoc _ _ _ _ _ _ _ _ hq hF hR).eqSymm.eqTrans
      (jet_mul_congr _ _ _ _ _ (jet_power_succ _ _ _ _ _ _ _).eqSymm (.eqRefl _))

#print axioms word_euler_power_succ

end LeanProofs.IPRA.Algebra.FiniteSeries
