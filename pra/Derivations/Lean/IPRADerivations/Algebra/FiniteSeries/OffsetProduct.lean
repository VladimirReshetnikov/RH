import IPRADerivations.Algebra.FiniteSeries.OffsetDilation
import IPRADerivations.Algebra.FiniteSeries.ScaleProduct
import IPRADerivations.Algebra.FiniteSeries.ScaledConvolution

/-! # Offsets add in a homogeneous product

An early term vanishes before its degree enters the calculation.
On the remaining pairs the truncated differences add exactly. -/

set_option autoImplicit false
set_option maxHeartbeats 2300000
set_option maxRecDepth 7400

namespace LeanProofs.IPRA.Algebra.FiniteSeries

open_ipra
open Coefficients
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry)
open LeanProofs.IPRA.Foundations.SequenceComposition (entry_congr sequence_eq_of_entries)

variable [Coefficients] {n : ℕ} {Γ : List (Fm PTm n)}

omit [Coefficients] in
private theorem split_offset (i j a b : PTm n)
    (hi : Γ ⊢[PRAAx] le a i) (hj : Γ ⊢[PRAAx] le b j) :
    Γ ⊢[PRAAx] monus (i+j) (a+b) ≐ monus i a + monus j b := by
  refine (congrMonus ?_ (.eqRefl _)).eqTrans (add_monus _ _)
  refine (congrAdd (eq_add_of_le hi) (eq_add_of_le hj)).eqTrans ?_
  ipra_ring

private theorem offset_pair (q F R S d U p a b A B i j : PTm n)
    (lowA : Γ ⊢[PRAAx] jetVanish q F (wordLength d U) A (wordBlock d U * a))
    (lowB : Γ ⊢[PRAAx] jetVanish q F (wordLength d U) B (wordBlock d U * b))
    (hi : Γ ⊢[PRAAx] lt i (wordLength d U)) (hj : Γ ⊢[PRAAx] lt j (wordLength d U)) :
    let K := wordBlock d U
    let c := coeffMul q F R S (entry A i) (entry B j)
    Γ ⊢[PRAAx] coeffScale q F (pw p (monus (quo i K + quo j K) (a+b))) c ≐
      coeffScale q F (pw p (monus (quo i K) a) * pw p (monus (quo j K) b)) c := by
  intro K c
  ipra_cases (lt_or_le (quo i K) a) as [lo,leA] with [lowA,lowB,hi,hj]
  · have nil := jet_vanish_at _ _ _ _ _ _ lowA hi (word_index_low _ _ _ _ lo)
    have z := (mul_pair_congr q F R S nil (.eqRefl (entry B j))).eqTrans
      (empty_left_product _ _ _ _ _)
    unfold c
    ipra_rw [z,scalar_zero_vec,scalar_zero_vec] using [subst_coeffScale]
  ipra_cases (lt_or_le (quo j K) b) as [lo,leB] with [lowB,hj,leA]
  · have nil := jet_vanish_at _ _ _ _ _ _ lowB hj (word_index_low _ _ _ _ lo)
    have z := (mul_pair_congr q F R S (.eqRefl (entry A i)) nil).eqTrans
      (empty_product _ _ _ _ _)
    unfold c
    ipra_rw [z,scalar_zero_vec,scalar_zero_vec] using [subst_coeffScale]
  ipra_rw [split_offset _ _ _ _ leA leB,pw_add] using [subst_coeffScale,pw]

theorem offset_dilation_mul (q F R S d U p a b A B : PTm n)
    (hq : Γ ⊢[PRAAx] le one q) (hF : Γ ⊢[PRAAx] le one F)
    (hA : Γ ⊢[PRAAx] jetSupport wordMask (pairT d U) q F (wordLength d U) A)
    (hB : Γ ⊢[PRAAx] jetSupport wordMask (pairT d U) q F (wordLength d U) B)
    (lowA : Γ ⊢[PRAAx] jetVanish q F (wordLength d U) A (wordBlock d U * a))
    (lowB : Γ ⊢[PRAAx] jetVanish q F (wordLength d U) B (wordBlock d U * b)) :
    let N := wordLength d U
    let D := offsetDilation q F d U p
    Γ ⊢[PRAAx] D (a+b) (jetMul q F R S N A B) ≐ jetMul q F R S N (D a A) (D b B) := by
  intro N D
  refine sequence_eq_of_entries _ _ _ _ _ ?_
  unfold N D
  ipra_enter [hm] with [hq,hF,hA,hB,lowA,lowB] using [subst_offsetDilation,subst_wordLength,
    subst_jetMul,subst_jetSupport,subst_wordBlock,subst_jetVanish]
  refine (offset_dilation_at _ _ _ _ _ _ _ _ hm).eqTrans ?_
  refine scaled_convolution _ _ _ _ _ _ _ _ _ _ _ _ _ hq hm hA hB
    (offset_dilation_support _ _ _ _ _ _ _ hA) (offset_dilation_support _ _ _ _ _ _ _ hB) ?_
  ipra_enter [hi,left,right] with [hq,hF,hm,lowA,lowB] using [subst_offsetDilation,subst_wordLength,
    subst_convolutionPair,subst_wordBlock,subst_jetVanish,pw,quo]
  have deg := (word_degree_split _ _ _ _ hm hi left right).andE₁
  have l := lt_of_le_of_lt (Common.le_of_lt_succ hi) hm
  have r := lt_of_le_of_lt (Common.monus_le_self _ (var 0)) hm
  unfold convolutionPair
  refine Prf.eqTrans ?_ (mul_pair_congr _ _ _ _ (offset_dilation_at _ _ _ _ _ _ _ _ l)
    (offset_dilation_at _ _ _ _ _ _ _ _ r)).eqSymm
  ipra_rw [deg] using [subst_coeffScale,pw]
  exact (offset_pair _ _ _ _ _ _ _ _ _ _ _ _ _ lowA lowB l r).eqTrans
    (coeff_scale_product _ _ _ _ _ _ _ _ hq hF).eqSymm

#print axioms offset_dilation_mul

end LeanProofs.IPRA.Algebra.FiniteSeries
