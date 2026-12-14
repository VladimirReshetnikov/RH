import IPRADerivations.Algebra.FiniteSeries.DegreeWeights
import IPRADerivations.Algebra.FiniteSeries.ScaleProduct
import IPRADerivations.Algebra.FiniteSeries.ScaledConvolution
import IPRADerivations.Foundations.SequenceEntries

/-! # Multiplicativity of homogeneous scaling

Multiply the coefficient in degree j by p^j. Only the total degree
matters, even though convolution uses the full packed position.
The scalar p is arbitrary and need not be invertible. -/

set_option autoImplicit false
set_option maxHeartbeats 2050000
set_option maxRecDepth 7400

namespace LeanProofs.IPRA.Algebra.FiniteSeries

open_ipra
open Coefficients
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry sequence subst_sequence sequence_decode)
open LeanProofs.IPRA.Foundations.SequenceComposition (entry_congr sequence_congr_bounded sequence_eq_of_entries)

variable [Coefficients] {n : ℕ} {Γ : List (Fm PTm n)}

theorem word_dilation_mul (q F R S d U p A B : PTm n)
    (hq : Γ ⊢[PRAAx] le one q) (hF : Γ ⊢[PRAAx] le one F)
    (hA : Γ ⊢[PRAAx] jetSupport wordMask (pairT d U) q F (wordLength d U) A)
    (hB : Γ ⊢[PRAAx] jetSupport wordMask (pairT d U) q F (wordLength d U) B) :
    let N := wordLength d U
    let D := wordDilation q F d U p
    Γ ⊢[PRAAx] D (jetMul q F R S N A B) ≐ jetMul q F R S N (D A) (D B) := by
  intro N D
  refine sequence_eq_of_entries _ _ _ _ _ ?_
  unfold N D
  ipra_enter [hm] with [hq,hF,hA,hB] using [subst_wordDilation,subst_wordLength,subst_jetMul,
    subst_jetSupport]
  refine (word_dilation_at _ _ _ _ _ _ _ hm).eqTrans ?_
  refine scaled_convolution _ _ _ _ _ _ _ _ _ _ _ _ _ hq hm hA hB
    (degree_weights_support _ _ _ _ _ _ _ hA) (degree_weights_support _ _ _ _ _ _ _ hB) ?_
  ipra_enter [hi,left,right] with [hq,hF,hm] using [subst_wordDilation,subst_wordLength,
    subst_convolutionPair,subst_wordBlock,pw,quo]
  have deg := (word_degree_split _ _ _ _ hm hi left right).andE₁
  have l := lt_of_le_of_lt (Common.le_of_lt_succ hi) hm
  have r := lt_of_le_of_lt (Common.monus_le_self _ (var 0)) hm
  unfold convolutionPair
  refine Prf.eqTrans ?_ (mul_pair_congr _ _ _ _ (word_dilation_at _ _ _ _ _ _ _ l)
    (word_dilation_at _ _ _ _ _ _ _ r)).eqSymm
  ipra_rw [deg,pw_add] using [subst_coeffScale,pw]
  exact (coeff_scale_product _ _ _ _ _ _ _ _ hq hF).eqSymm

#print axioms word_dilation_mul

end LeanProofs.IPRA.Algebra.FiniteSeries
