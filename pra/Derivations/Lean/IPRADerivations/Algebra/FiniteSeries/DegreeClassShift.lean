import IPRADerivations.Algebra.FiniteSeries.DegreeClass
import IPRADerivations.Algebra.FiniteSeries.WordHomogeneous
import IPRADerivations.Algebra.FiniteSeries.ScaledConvolution
import IPRADerivations.Foundations.ChineseRemainder

/-! # Translating degree projections by a homogeneous factor

On the support of the convolution the two degrees add. A factor
concentrated in degree b therefore shifts the selected class by b.
-/

set_option autoImplicit false
set_option maxHeartbeats 1850000
set_option maxRecDepth 7400

namespace LeanProofs.IPRA.Algebra.FiniteSeries

open_ipra
open Coefficients
open LeanProofs.IPRA.Analysis.RationalArithmetic (select subst_select)
open LeanProofs.IPRA.Foundations.ChineseRemainder (rem_of_balanced_add rem_eq_of_eq eq_add_quo_of_rem_eq)
open LeanProofs.IPRA.Foundations.SequenceComposition (sequence_eq_of_entries)

variable {n : ℕ} {Γ : List (Fm PTm n)}

theorem degree_class_translate (m i a b : PTm n) (hm : Γ ⊢[PRAAx] le one m) :
    Γ ⊢[PRAAx] eqb (rem (i+b) m) (rem (a+b) m) ≐ eqb (rem i m) (rem a m) := by
  have pos := Common.pos_of_one_le hm
  ipra_cases (eq_or_ne (rem i m) (rem a m)) as [same,diff] with [pos]
  · refine (eqb_of_eq ?_).eqTrans (eqb_of_eq same).eqSymm
    refine rem_eq_of_eq pos (k₁ := quo a m) (k₂ := quo i m) ?_
    ipra_lc natEq (eq_add_quo_of_rem_eq pos same)
  · refine (eqb_of_ne ?_).eqTrans (eqb_of_ne diff).eqSymm
    exact .impI (diff.wk.impE (rem_of_balanced_add pos.wk (.eqRefl _) (.eqRefl _) (.eqRefl _) .hyp0))

variable [Coefficients]

private theorem scale_zero_pair (q F R S x y A B : PTm n)
    (nil : Γ ⊢[PRAAx] B ≐ coeffZero q F) :
    Γ ⊢[PRAAx] coeffScale q F x (coeffMul q F R S A B) ≐
      coeffScale q F y (coeffMul q F R S A B) := by
  ipra_rw [nil,empty_product,scalar_zero_vec,scalar_zero_vec] using [subst_coeffMul,subst_coeffScale]

theorem degree_class_mul_homogeneous (q F R S d L m a b A Z : PTm n)
    (hq : Γ ⊢[PRAAx] le one q) (hm : Γ ⊢[PRAAx] le one m)
    (hA : Γ ⊢[PRAAx] jetSupport wordMask (pairT d L) q F (wordLength d L) A)
    (hZ : Γ ⊢[PRAAx] jetSupport wordMask (pairT d L) q F (wordLength d L) Z)
    (hom : Γ ⊢[PRAAx] wordHomogeneous q F d L b Z) :
    let mul := jetMul q F R S (wordLength d L)
    Γ ⊢[PRAAx] degreeClass q F d L m (a+b) (mul A Z) ≐ mul (degreeClass q F d L m a A) Z := by
  dsimp only
  refine sequence_eq_of_entries _ _ _ _ _ ?_
  ipra_enter [ht] with [hq,hm,hA,hZ,hom] using
    [subst_degreeClass,subst_wordLength,subst_jetMul,subst_jetSupport,subst_wordHomogeneous]
  ipra_scope t sh₁ Δ₁ shifting [d,L,b]
  refine (degree_class_at _ _ _ _ _ _ _ _ ht).eqTrans ?_
  refine scaled_convolution _ _ _ _ _ _ _ _ _ _ _ _ _ hq ht hA hZ
    (degree_class_support _ _ _ _ _ _ _ hA) hZ ?_
  ipra_enter [hi,left,right] with [hq,hm,hom,ht] using [subst_degreeClass,subst_wordLength,
    subst_convolutionPair,subst_wordBlock,subst_wordHomogeneous,subst_select,subst_eqb,rem,quo]
  ipra_scope i sh Δ shifting [d',L',b']
  have deg := (word_degree_split _ _ _ _ ht hi left right).andE₁
  have l := lt_of_le_of_lt (Common.le_of_lt_succ hi) ht
  have r := lt_of_le_of_lt (Common.monus_le_self _ i) ht
  unfold convolutionPair
  refine Prf.eqTrans ?_ ((mul_pair_congr _ _ _ _ (degree_class_at _ _ _ _ _ _ _ _ l)
    (.eqRefl _)).eqTrans (coeff_scalar_left _ _ _ _ _ _ _ hq)).eqSymm
  ipra_cases (eq_or_ne (quo (monus (sh t) i) (wordBlock d'' L'')) b'') as [hit,off] with [hm,deg,hom,r]
  · ipra_rw [deg,hit,degree_class_translate _ _ _ _ hm] using [subst_coeffScale,subst_select,subst_eqb,rem]
  · exact scale_zero_pair _ _ _ _ _ _ _ _ (word_homogeneous_at _ _ _ _ _ _ _ hom r off)

theorem degree_class_shift (q F R S d L m a A Z : PTm n)
    (hq : Γ ⊢[PRAAx] le one q) (hm : Γ ⊢[PRAAx] le one m)
    (hA : Γ ⊢[PRAAx] jetSupport wordMask (pairT d L) q F (wordLength d L) A)
    (hZ : Γ ⊢[PRAAx] jetSupport wordMask (pairT d L) q F (wordLength d L) Z)
    (hom : Γ ⊢[PRAAx] wordHomogeneous q F d L one Z) :
    let mul := jetMul q F R S (wordLength d L)
    Γ ⊢[PRAAx] degreeClass q F d L m (succ a) (mul A Z) ≐ mul (degreeClass q F d L m a A) Z := by
  dsimp only
  ipra_rw [succ_eq_add_one] using [subst_degreeClass]
  exact degree_class_mul_homogeneous _ _ _ _ _ _ _ _ _ _ _ hq hm hA hZ hom

#print axioms degree_class_translate
#print axioms degree_class_mul_homogeneous
#print axioms degree_class_shift

end LeanProofs.IPRA.Algebra.FiniteSeries
