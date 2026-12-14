import IPRADerivations.Algebra.FiniteSeries.WordHomogeneous
import IPRADerivations.Algebra.FiniteSeries.WordDegreeBounds

/-! # Multiplying homogeneous jets

The support mask rules out carries in the packed exponent word.
Thus on any surviving convolution pair the degrees must add. -/

set_option autoImplicit false
set_option maxHeartbeats 1550000
set_option maxRecDepth 7400

namespace LeanProofs.IPRA.Algebra.FiniteSeries

open_ipra
open Coefficients

variable [Coefficients] {n : ℕ} {Γ : List (Fm PTm n)}

private theorem homogeneous_pair (q F R S d L a b A B m i : PTm n)
    (hA : Γ ⊢[PRAAx] jetSupport wordMask (pairT d L) q F (wordLength d L) A)
    (hB : Γ ⊢[PRAAx] jetSupport wordMask (pairT d L) q F (wordLength d L) B)
    (da : Γ ⊢[PRAAx] wordHomogeneous q F d L a A)
    (db : Γ ⊢[PRAAx] wordHomogeneous q F d L b B)
    (hm : Γ ⊢[PRAAx] lt m (wordLength d L))
    (out : Γ ⊢[PRAAx] neg (quo m (wordBlock d L) ≐ a+b))
    (hi : Γ ⊢[PRAAx] lt i (succ m)) :
    Γ ⊢[PRAAx] convolutionPair q F R S A B m i ≐ coeffZero q F := by
  have l := lt_of_le_of_lt (Common.le_of_lt_succ hi) hm
  have r := lt_of_le_of_lt (Common.monus_le_self m i) hm
  unfold convolutionPair
  ipra_cases (eq_or_ne (inst2 wordMask i (pairT d L)) zero) as [left,off]
    with [hA,hB,da,db,hm,out,hi,l,r]
  · ipra_cases (eq_or_ne (inst2 wordMask (monus m i) (pairT d L)) zero) as [right,off]
      with [hB,da,db,hm,out,hi,l,r,left]
    · have split := (word_degree_split _ _ _ _ hm hi left right).andE₁
      ipra_cases (eq_or_ne (quo i (wordBlock d L)) a) as [hit,off] with [da,db,l,r,out,split]
      · have miss : _ ⊢[PRAAx] neg (quo (monus m i) (wordBlock d L) ≐ b) :=
          .impI (out.wk.impE (split.wk.eqTrans (congrAdd hit.wk .hyp0)))
        have nil := word_homogeneous_at _ _ _ _ _ _ _ db r miss
        exact (mul_pair_congr _ _ _ _ (.eqRefl _) nil).eqTrans (empty_product _ _ _ _ _)
      · have nil := word_homogeneous_at _ _ _ _ _ _ _ da l off
        exact (mul_pair_congr _ _ _ _ nil (.eqRefl _)).eqTrans (empty_left_product _ _ _ _ _)
    · have nil := jet_support_at _ _ _ _ _ _ _ hB r off
      exact (mul_pair_congr _ _ _ _ (.eqRefl _) nil).eqTrans (empty_product _ _ _ _ _)
  · have nil := jet_support_at _ _ _ _ _ _ _ hA l off
    exact (mul_pair_congr _ _ _ _ nil (.eqRefl _)).eqTrans (empty_left_product _ _ _ _ _)

theorem word_homogeneous_mul (q F R S d L a b A B : PTm n)
    (hA : Γ ⊢[PRAAx] jetSupport wordMask (pairT d L) q F (wordLength d L) A)
    (hB : Γ ⊢[PRAAx] jetSupport wordMask (pairT d L) q F (wordLength d L) B)
    (da : Γ ⊢[PRAAx] wordHomogeneous q F d L a A)
    (db : Γ ⊢[PRAAx] wordHomogeneous q F d L b B) :
    Γ ⊢[PRAAx] wordHomogeneous q F d L (a+b) (jetMul q F R S (wordLength d L) A B) := by
  unfold wordHomogeneous
  ipra_enter [hm,out] with [hA,hB,da,db] using [subst_jetSupport,subst_wordHomogeneous,
    subst_wordLength,subst_wordBlock,subst_jetMul]
  refine (jet_mul_at _ _ _ _ _ _ _ _ hm).eqTrans (fold_zero _ _ _ _ _ ?_)
  ipra_enter [hi] with [hA,hB,da,db,hm,out] using [subst_jetSupport,subst_wordHomogeneous,
    subst_wordLength,subst_wordBlock,subst_crossData,quo]
  exact (convolution_pair_at _ _ _ _ _ _ _ _).eqTrans
    (homogeneous_pair _ _ _ _ _ _ _ _ _ _ _ _ hA hB da db hm out hi)

#print axioms word_homogeneous_mul

end LeanProofs.IPRA.Algebra.FiniteSeries
