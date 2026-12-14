import IPRADerivations.Algebra.FiniteSeries.EulerOperator
import IPRADerivations.Algebra.FiniteSeries.ScaledConvolution

/-! # Leibniz rule for the Euler operator

The degree splits additively on each contributing pair. When a
packed address is off the support mask the product at that pair
vanishes, so the splitting rule is only needed on the mask. -/

set_option autoImplicit false
set_option maxHeartbeats 1650000
set_option maxRecDepth 7400

namespace LeanProofs.IPRA.Algebra.FiniteSeries

open_ipra
open Coefficients
open LeanProofs.IPRA.Foundations.SequenceComposition (sequence_eq_of_entries)
open private interchange from IPRADerivations.Algebra.FiniteSeries.Folds

variable [Coefficients] {n : ℕ} {Γ : List (Fm PTm n)}

theorem fold_scale_add (f g u : PTm 2) (q F a N x y z : PTm n) (hq : Γ ⊢[PRAAx] le one q)
    (h : Γ ⊢[PRAAx] Fm.all (lt (var 0) (Syn.shift N) ⟶
      coeffScale (Syn.shift q) (Syn.shift F) (Syn.shift a) (inst2 f (var 0) (Syn.shift x)) ≐
      coeffAdd (Syn.shift q) (Syn.shift F) (inst2 g (var 0) (Syn.shift y)) (inst2 u (var 0) (Syn.shift z)))) :
    Γ ⊢[PRAAx] coeffScale q F a (coeffSum f q F N x) ≐
      coeffAdd q F (coeffSum g q F N y) (coeffSum u q F N z) := by
  ipra_induct_upto N using [subst_coeffScale,subst_coeffSum,subst_coeffAdd]
  · ipra_rw [coeff_sum_zero f,coeff_sum_zero g,coeff_sum_zero u] using [subst_coeffScale,subst_coeffAdd]
    exact (scalar_zero_vec _ _ _).eqTrans (empty_add_empty _ _).eqSymm
  · ipra_step [ih,hi] with [hq] using [subst_coeffScale,subst_coeffSum,subst_coeffAdd]
    ipra_rw [coeff_sum_succ f,coeff_sum_succ g,coeff_sum_succ u,scalar_sum_vec _ _ _ _ _ hq]
      using [subst_coeffScale,subst_coeffAdd]
    exact (sum_congr _ _ ih (h.allOpen.wk2.impE hi)).eqTrans (interchange _ _ _ _ _ _ hq)

private theorem euler_pair (q F R S d L A B m i : PTm n)
    (hq : Γ ⊢[PRAAx] le one q) (hF : Γ ⊢[PRAAx] le one F)
    (hA : Γ ⊢[PRAAx] jetSupport wordMask (pairT d L) q F (wordLength d L) A)
    (hB : Γ ⊢[PRAAx] jetSupport wordMask (pairT d L) q F (wordLength d L) B)
    (hm : Γ ⊢[PRAAx] lt m (wordLength d L)) (hi : Γ ⊢[PRAAx] lt i (succ m)) :
    let E := wordEuler q F d L
    Γ ⊢[PRAAx] coeffScale q F (quo m (wordBlock d L)) (convolutionPair q F R S A B m i) ≐
      coeffAdd q F (convolutionPair q F R S (E A) B m i) (convolutionPair q F R S A (E B) m i) := by
  dsimp only
  have l := lt_of_le_of_lt (Common.le_of_lt_succ hi) hm
  have r := lt_of_le_of_lt (Common.monus_le_self m i) hm
  unfold convolutionPair
  refine Prf.eqTrans ?_ (sum_congr _ _
    ((mul_pair_congr _ _ _ _ (word_euler_at _ _ _ _ _ _ l) (.eqRefl _)).eqTrans
      (coeff_scalar_left _ _ _ _ _ _ _ hq))
    ((mul_pair_congr _ _ _ _ (.eqRefl _) (word_euler_at _ _ _ _ _ _ r)).eqTrans
      (coeff_scalar_right _ _ _ _ _ _ _ hq hF))).eqSymm
  refine Prf.eqTrans ?_ (scalar_add_vec _ _ _ _ _ hq)
  ipra_cases (eq_or_ne (inst2 wordMask i (pairT d L)) zero) as [left,off] with [hA,hB,hm,hi,l,r]
  · ipra_cases (eq_or_ne (inst2 wordMask (monus m i) (pairT d L)) zero) as [right,off] with [hB,hm,hi,r,left]
    · ipra_rw [(word_degree_split _ _ _ _ hm hi left right).andE₁] using [subst_coeffScale]
    · have nil := jet_support_at _ _ _ _ _ _ _ hB r off
      ipra_rw [nil,empty_product,scalar_zero_vec,scalar_zero_vec] using [subst_coeffMul,subst_coeffScale]
  · have nil := jet_support_at _ _ _ _ _ _ _ hA l off
    ipra_rw [nil,empty_left_product,scalar_zero_vec,scalar_zero_vec] using [subst_coeffMul,subst_coeffScale]

theorem word_euler_mul (q F R S d L A B : PTm n)
    (hq : Γ ⊢[PRAAx] le one q) (hF : Γ ⊢[PRAAx] le one F)
    (hA : Γ ⊢[PRAAx] jetSupport wordMask (pairT d L) q F (wordLength d L) A)
    (hB : Γ ⊢[PRAAx] jetSupport wordMask (pairT d L) q F (wordLength d L) B) :
    let N := wordLength d L
    let E := wordEuler q F d L
    let mul := jetMul q F R S N
    Γ ⊢[PRAAx] E (mul A B) ≐ jetAdd q F N (mul (E A) B) (mul A (E B)) := by
  dsimp only
  refine sequence_eq_of_entries _ _ _ _ _ ?_
  ipra_enter [hm] with [hq,hF,hA,hB] using [subst_wordEuler,subst_wordLength,
    subst_jetMul,subst_jetAdd,subst_jetSupport]
  refine (word_euler_at _ _ _ _ _ _ hm).eqTrans ?_
  refine (scalar_right_congr _ _ _ (jet_mul_at _ _ _ _ _ _ _ _ hm)).eqTrans ?_
  refine Prf.eqTrans ?_ ((jet_add_at _ _ _ _ _ _ hm).eqTrans
    (sum_congr _ _ (jet_mul_at _ _ _ _ _ _ _ _ hm) (jet_mul_at _ _ _ _ _ _ _ _ hm))).eqSymm
  refine fold_scale_add _ _ _ _ _ _ _ _ _ _ hq ?_
  ipra_enter [hi] with [hq,hF,hA,hB,hm] using [subst_wordEuler,subst_wordLength,
    subst_wordBlock,subst_jetSupport,subst_crossData,quo]
  refine (scalar_right_congr _ _ _ (convolution_pair_at _ _ _ _ _ _ _ _)).eqTrans ?_
  refine Prf.eqTrans ?_ (sum_congr _ _ (convolution_pair_at _ _ _ _ _ _ _ _)
    (convolution_pair_at _ _ _ _ _ _ _ _)).eqSymm
  exact euler_pair _ _ _ _ _ _ _ _ _ _ hq hF hA hB hm hi

#print axioms fold_scale_add
#print axioms word_euler_mul

end LeanProofs.IPRA.Algebra.FiniteSeries
