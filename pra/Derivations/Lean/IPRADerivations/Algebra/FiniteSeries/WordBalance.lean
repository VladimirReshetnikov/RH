import IPRADerivations.Algebra.FiniteSeries.DegreeWeights
import IPRADerivations.Algebra.FiniteSeries.ScaleProduct
import IPRADerivations.Algebra.FiniteSeries.ScaledConvolution
import IPRADerivations.Foundations.SequenceEntries

/-! # Move the unused degree from a factor to a whole product

If the right factor carries p^(d−j) in degree j, the same product
results from dilating the left factor and applying p^(d−k) to each
output degree k. No division in the coefficient ring is used. -/

set_option autoImplicit false
set_option maxHeartbeats 1900000
set_option maxRecDepth 7400

namespace LeanProofs.IPRA.Algebra.FiniteSeries

open_ipra
open Coefficients
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry sequence subst_sequence sequence_decode)
open LeanProofs.IPRA.Foundations.SequenceComposition (entry_congr sequence_congr_bounded sequence_eq_of_entries)

variable [Coefficients] {n : ℕ} {Γ : List (Fm PTm n)}

theorem word_balance_mul (q F R S d U p A B : PTm n)
    (hq : Γ ⊢[PRAAx] le one q) (hF : Γ ⊢[PRAAx] le one F)
    (hA : Γ ⊢[PRAAx] jetSupport wordMask (pairT d U) q F (wordLength d U) A)
    (hB : Γ ⊢[PRAAx] jetSupport wordMask (pairT d U) q F (wordLength d U) B) :
    let N := wordLength d U
    let E := wordBalance q F d U p
    Γ ⊢[PRAAx] E (jetMul q F R S N (wordDilation q F d U p A) B) ≐ jetMul q F R S N A (E B) := by
  intro N E
  refine sequence_eq_of_entries _ _ _ _ _ ?_
  unfold N E
  ipra_enter [hm] with [hq,hF,hA,hB] using [subst_wordDilation,subst_wordBalance,subst_wordLength,
    subst_jetMul,subst_jetSupport]
  refine (word_balance_at _ _ _ _ _ _ _ hm).eqTrans ?_
  refine scaled_convolution _ _ _ _ _ _ _ _ _ _ _ _ _ hq hm
    (degree_weights_support _ _ _ _ _ _ _ hA) hB hA (degree_weights_support _ _ _ _ _ _ _ hB) ?_
  ipra_enter [hi,left,right] with [hq,hF,hm] using [subst_wordDilation,subst_wordBalance,
    subst_wordLength,subst_convolutionPair,subst_wordBlock,pw,quo]
  have deg := (word_degree_split _ _ _ _ hm hi left right).andE₂
  have l := lt_of_le_of_lt (Common.le_of_lt_succ hi) hm
  have r := lt_of_le_of_lt (Common.monus_le_self _ (var 0)) hm
  unfold convolutionPair
  refine (scalar_right_congr _ _ _ (mul_pair_congr _ _ _ _
    (word_dilation_at _ _ _ _ _ _ _ l) (.eqRefl _))).eqTrans ?_
  refine Prf.eqTrans ?_ (mul_pair_congr _ _ _ _ (.eqRefl _) (word_balance_at _ _ _ _ _ _ _ r)).eqSymm
  ipra_rw [deg,pw_add] using [subst_coeffScale,subst_coeffMul,pw]
  exact (coeff_scale_transfer _ _ _ _ _ _ _ _ hq hF).eqSymm

#print axioms word_balance_mul

end LeanProofs.IPRA.Algebra.FiniteSeries
