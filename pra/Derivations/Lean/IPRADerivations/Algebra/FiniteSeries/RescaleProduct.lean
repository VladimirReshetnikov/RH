import IPRADerivations.Algebra.FiniteSeries.WordRescale
import IPRADerivations.Algebra.FiniteSeries.ScaledConvolution
import IPRADerivations.Algebra.FiniteSeries.CoefficientPowers
import IPRADerivations.Foundations.SequenceEntries

/-! # Rescaling by a coefficient preserves products of supported word series

On each contributing pair, the degree of the output is the sum of
the two input degrees. The remaining pairs contribute zero regardless
of the powers assigned by the packed addresses. -/

set_option autoImplicit false
set_option maxHeartbeats 2100000
set_option maxRecDepth 7400

namespace LeanProofs.IPRA.Algebra.FiniteSeries

open_ipra
open Coefficients
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry)
open LeanProofs.IPRA.Foundations.SequenceComposition (sequence_eq_of_entries)

variable [Coefficients] {n : ℕ} {Γ : List (Fm PTm n)}

theorem coeff_mul_interchange (q F R S A B C D : PTm n)
    (hq : Γ ⊢[PRAAx] le two q) (hF : Γ ⊢[PRAAx] le one F) (hR : Γ ⊢[PRAAx] lt R (pw q F)) :
    let mul := coeffMul q F R S
    Γ ⊢[PRAAx] mul (mul A B) (mul C D) ≐ mul (mul A C) (mul B D) := by
  intro mul
  have assoc := fun X Y Z => coeff_mul_assoc q F R S X Y Z hq hF hR
  refine (assoc A B (mul C D)).eqTrans (Prf.eqTrans ?_ (assoc A C (mul B D)).eqSymm)
  refine mul_pair_congr _ _ _ _ (.eqRefl _) ?_
  refine (assoc B C D).eqSymm.eqTrans (Prf.eqTrans ?_ (assoc C B D))
  exact mul_pair_congr _ _ _ _ (coeff_mul_comm _ _ _ _ _ _ (le_trans Common.one_le_two hq) hF)
    (.eqRefl _)

private theorem rescale_pair (q F R S d L z A B m i : PTm n)
    (hq : Γ ⊢[PRAAx] le two q) (hF : Γ ⊢[PRAAx] le one F) (hR : Γ ⊢[PRAAx] lt R (pw q F))
    (hA : Γ ⊢[PRAAx] jetSupport wordMask (pairT d L) q F (wordLength d L) A)
    (hB : Γ ⊢[PRAAx] jetSupport wordMask (pairT d L) q F (wordLength d L) B)
    (hm : Γ ⊢[PRAAx] lt m (wordLength d L)) (hi : Γ ⊢[PRAAx] lt i (succ m)) :
    let D := wordRescale q F R S d L z
    Γ ⊢[PRAAx] coeffMul q F R S (coeffPower q F R S z (quo m (wordBlock d L)))
      (convolutionPair q F R S A B m i) ≐ convolutionPair q F R S (D A) (D B) m i := by
  intro D
  have l := lt_of_le_of_lt (Common.le_of_lt_succ hi) hm
  have r := lt_of_le_of_lt (Common.monus_le_self m i) hm
  unfold convolutionPair
  refine Prf.eqTrans ?_ (mul_pair_congr _ _ _ _ (word_rescale_at _ _ _ _ _ _ _ _ _ l)
    (word_rescale_at _ _ _ _ _ _ _ _ _ r)).eqSymm
  refine Prf.eqTrans ?_ (coeff_mul_interchange _ _ _ _ _ _ _ _ hq hF hR)
  ipra_cases (eq_or_ne (inst2 wordMask i (pairT d L)) zero) as [left,off] with
    [hq,hF,hR,hA,hB,hm,hi,l,r]
  · ipra_cases (eq_or_ne (inst2 wordMask (monus m i) (pairT d L)) zero) as [right,off] with
      [hq,hF,hR,hB,hm,hi,r,left]
    · have deg := (word_degree_split _ _ _ _ hm hi left right).andE₁
      refine mul_pair_congr _ _ _ _ ?_ (.eqRefl _)
      exact (coeff_power_congr _ _ _ _ (.eqRefl _) deg).eqTrans
        (coeff_power_add _ _ _ _ _ _ _ hq hF hR)
    · have nil := jet_support_at _ _ _ _ _ _ _ hB r off
      ipra_rw [nil,empty_product,empty_product,empty_product] using [subst_coeffMul]
  · have nil := jet_support_at _ _ _ _ _ _ _ hA l off
    ipra_rw [nil,empty_left_product,empty_product,empty_product] using [subst_coeffMul]

theorem word_rescale_mul (q F R S d L z A B : PTm n)
    (hq : Γ ⊢[PRAAx] le two q) (hF : Γ ⊢[PRAAx] le one F) (hR : Γ ⊢[PRAAx] lt R (pw q F))
    (hA : Γ ⊢[PRAAx] jetSupport wordMask (pairT d L) q F (wordLength d L) A)
    (hB : Γ ⊢[PRAAx] jetSupport wordMask (pairT d L) q F (wordLength d L) B) :
    let N := wordLength d L
    let D := wordRescale q F R S d L z
    Γ ⊢[PRAAx] D (jetMul q F R S N A B) ≐ jetMul q F R S N (D A) (D B) := by
  intro N D
  refine sequence_eq_of_entries _ _ _ _ _ ?_
  unfold N D
  ipra_enter [hm] with [hq,hF,hR,hA,hB] using [subst_wordRescale,subst_wordLength,
    subst_jetMul,subst_jetSupport,pw]
  refine (word_rescale_at _ _ _ _ _ _ _ _ _ hm).eqTrans ?_
  refine (mul_pair_congr _ _ _ _ (.eqRefl _) (jet_mul_at _ _ _ _ _ _ _ _ hm)).eqTrans ?_
  refine Prf.eqTrans ?_ (jet_mul_at _ _ _ _ _ _ _ _ hm).eqSymm
  refine fold_product _ _ _ _ _ _ _ _ _ _ (le_trans Common.one_le_two hq) ?_
  ipra_enter [hi] with [hq,hF,hR,hA,hB,hm] using [subst_wordRescale,subst_wordLength,
    subst_wordBlock,subst_jetSupport,subst_crossData,subst_coeffPower,quo,pw]
  refine (mul_pair_congr _ _ _ _ (.eqRefl _) (convolution_pair_at _ _ _ _ _ _ _ _)).eqTrans ?_
  refine Prf.eqTrans ?_ (convolution_pair_at _ _ _ _ _ _ _ _).eqSymm
  exact rescale_pair _ _ _ _ _ _ _ _ _ _ _ hq hF hR hA hB hm hi

#print axioms coeff_mul_interchange
#print axioms word_rescale_mul

end LeanProofs.IPRA.Algebra.FiniteSeries
