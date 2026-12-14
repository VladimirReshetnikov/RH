import IPRADerivations.Algebra.FiniteSeries.EulerProduct
import IPRADerivations.Algebra.FiniteSeries.LogEuler
import IPRADerivations.Algebra.FiniteSeries.LogProduct
import IPRADerivations.Algebra.FiniteSeries.WordPowers

/-! # Logarithmic derivatives of products and natural powers -/

set_option autoImplicit false
set_option maxHeartbeats 1750000
set_option maxRecDepth 7400

namespace LeanProofs.IPRA.Algebra.FiniteSeries

open_ipra
open Coefficients

variable [Coefficients] {n : ℕ} {Γ : List (Fm PTm n)}

theorem log_euler_mul (q F R S d L A B U V : PTm n)
    (hq : Γ ⊢[PRAAx] le two q) (hF : Γ ⊢[PRAAx] le one F) (hR : Γ ⊢[PRAAx] lt R (pw q F))
    (hA : Γ ⊢[PRAAx] jetSupport wordMask (pairT d L) q F (wordLength d L) A)
    (hB : Γ ⊢[PRAAx] jetSupport wordMask (pairT d L) q F (wordLength d L) B)
    (a : Γ ⊢[PRAAx] logEuler q F R S d L A U) (b : Γ ⊢[PRAAx] logEuler q F R S d L B V) :
    let N := wordLength d L
    Γ ⊢[PRAAx] logEuler q F R S d L (jetMul q F R S N A B) (jetAdd q F N U V) := by
  refine (word_euler_mul _ _ _ _ _ _ _ _ (le_trans Common.one_le_two hq) hF hA hB).eqTrans ?_
  refine (jet_add_congr _ _ _ (jet_mul_congr _ _ _ _ _ a (.eqRefl _))
    (jet_mul_congr _ _ _ _ _ (.eqRefl _) b)).eqTrans ?_
  exact jet_log_product _ _ _ _ _ _ _ _ _ hq hF hR

variable [ModularCoefficients]

theorem log_euler_power (q F R S d L A U m : PTm n)
    (hq : Γ ⊢[PRAAx] le two q) (hF : Γ ⊢[PRAAx] le one F) (hR : Γ ⊢[PRAAx] lt R (pw q F))
    (hA : Γ ⊢[PRAAx] jetSupport wordMask (pairT d L) q F (wordLength d L) A)
    (row : Γ ⊢[PRAAx] logEuler q F R S d L A U) :
    Γ ⊢[PRAAx] logEuler q F R S d L (jetPower q F R S (wordLength d L) A m)
      (jetScale q F (wordLength d L) m U) := by
  have pos := le_trans Common.one_le_two hq
  unfold logEuler
  ipra_induct m using [subst_wordEuler,subst_jetMul,subst_wordLength,subst_jetPower,subst_jetScale]
  · ipra_rw [jet_power_zero,jet_scale_zero _ _ _ _ pos,jet_mul_zero] using [subst_wordEuler,subst_jetMul]
    exact word_euler_unit _ _ _ _ _ _ pos
  · ipra_step [ih] with [hq,hF,hR,hA,row,pos] using [subst_wordEuler,subst_jetMul,subst_wordLength,
      subst_jetPower,subst_jetScale,subst_logEuler,subst_jetSupport,pw]
    ipra_rw [jet_power_succ] using [subst_wordEuler,subst_jetMul]
    refine Prf.eqTrans ?_ (jet_log_succ _ _ _ _ _ _ _ _ pos hF)
    exact log_euler_mul _ _ _ _ _ _ _ _ _ _ hq hF hR
      (jet_support_power _ _ _ _ _ _ _ _ _ (word_mask_zero _ _) (word_support_closed _ _) hA)
      hA ih row

#print axioms log_euler_mul
#print axioms log_euler_power

end LeanProofs.IPRA.Algebra.FiniteSeries
