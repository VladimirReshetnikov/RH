import IPRADerivations.Algebra.FiniteSeries.EulerOperator
import IPRADerivations.Algebra.FiniteSeries.RescaleProduct
import IPRADerivations.Algebra.FiniteSeries.RescalePower

/-! # A logarithmic derivative equation for packed series

Write δA = A U without forming an inverse or using division.
The equation commutes with rescaling all variables by z. -/

set_option autoImplicit false
set_option maxHeartbeats 1300000
set_option maxRecDepth 7400

namespace LeanProofs.IPRA.Algebra.FiniteSeries

open_ipra
open Coefficients
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry sequence subst_sequence sequence_decode)
open LeanProofs.IPRA.Foundations.SequenceComposition (entry_congr sequence_congr_bounded sequence_eq_of_entries)

variable [Coefficients] {n : ℕ} {Γ : List (Fm PTm n)}

def logEuler (q F R S d L A U : PTm n) :=
  wordEuler q F d L A ≐ jetMul q F R S (wordLength d L) A U
omit [Coefficients] in
ipra_subst logEuler [subst_wordEuler,subst_jetMul,subst_wordLength]

theorem word_euler_rescale (q F R S d L z A : PTm n)
    (hq : Γ ⊢[PRAAx] le one q) (hF : Γ ⊢[PRAAx] le one F) :
    Γ ⊢[PRAAx] wordEuler q F d L (wordRescale q F R S d L z A) ≐
      wordRescale q F R S d L z (wordEuler q F d L A) := by
  refine sequence_eq_of_entries _ _ _ _ _ ?_
  ipra_enter [hi] with [hq,hF] using [subst_wordEuler,subst_wordLength,subst_wordRescale]
  refine (word_euler_at _ _ _ _ _ _ hi).eqTrans ?_
  refine (scalar_right_congr _ _ _ (word_rescale_at _ _ _ _ _ _ _ _ _ hi)).eqTrans ?_
  refine (coeff_scalar_right _ _ _ _ _ _ _ hq hF).eqSymm.eqTrans (Prf.eqSymm ?_)
  exact (word_rescale_at _ _ _ _ _ _ _ _ _ hi).eqTrans
    (mul_pair_congr _ _ _ _ (.eqRefl _) (word_euler_at _ _ _ _ _ _ hi))

theorem log_euler_rescale (q F R S d L z A U : PTm n)
    (hq : Γ ⊢[PRAAx] le two q) (hF : Γ ⊢[PRAAx] le one F) (hR : Γ ⊢[PRAAx] lt R (pw q F))
    (hA : Γ ⊢[PRAAx] jetSupport wordMask (pairT d L) q F (wordLength d L) A)
    (hU : Γ ⊢[PRAAx] jetSupport wordMask (pairT d L) q F (wordLength d L) U)
    (row : Γ ⊢[PRAAx] logEuler q F R S d L A U) :
    Γ ⊢[PRAAx] logEuler q F R S d L (wordRescale q F R S d L z A) (wordRescale q F R S d L z U) := by
  refine (word_euler_rescale _ _ _ _ _ _ _ _ (le_trans Common.one_le_two hq) hF).eqTrans ?_
  exact (word_rescale_congr _ _ _ _ _ _ (.eqRefl _) row).eqTrans
    (word_rescale_mul _ _ _ _ _ _ _ _ _ hq hF hR hA hU)

#print axioms word_euler_rescale
#print axioms log_euler_rescale

end LeanProofs.IPRA.Algebra.FiniteSeries
