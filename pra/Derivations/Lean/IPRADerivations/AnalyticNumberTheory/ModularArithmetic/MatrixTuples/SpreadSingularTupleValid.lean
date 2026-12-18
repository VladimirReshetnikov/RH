import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.MatrixTuples.SpreadSingularCode
import IPRADerivations.Combinatorics.WeightedTests.MatrixCodeTranslation

/-! # The permutation and two-sided inverse tests agree

The reciprocal computed from the preimages of the unit vectors
witnesses invertibility at every place. Conversely, a two-sided
inverse forces the vector kernel to vanish. -/

set_option autoImplicit false
set_option maxHeartbeats 850000
set_option maxRecDepth 19000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadSingular

open_ipra exports
open LeanProofs.IPRA.Combinatorics.WeightedTests.ResiduePivot hiding product_at
open Coded.Tuple (get get_lt get_congr limit_flat valid subst_valid)

variable {n : ℕ} {Γ : List (Fm PTm n)} {p d f a b : PTm n}

theorem valid_of_belongs (hp : Γ ⊢[PRAAx] le two p) (hd : Γ ⊢[PRAAx] le one d)
    (h : Γ ⊢[PRAAx] belongs p d f a) :
    Γ ⊢[PRAAx] valid p d f a := by
  refine .andI (lt_congr (.eqRefl _) (limit_flat _ _ _).eqSymm h.andE₁) ?_
  ipra_enter [hl] with [hp,hd,h] using [subst_belongs,Coded.Tuple.subst_get,Coded.subst_isUnit]
  have pos := le_trans Common.one_le_two hp
  let b := reciprocal (Syn.shift p) (Syn.shift d) (Syn.shift f) (Syn.shift a)
  have left := left_inverse _ _ _ _ hp hd h.andE₁ h.andE₂
  have right := right_inverse _ _ _ _ hp hd h.andE₂
  refine Coded.unit_of_inverse (get_lt _ _ _ pos) (.andI (get_lt _ b (var 0) pos) (.andI ?_ ?_))
  · exact (get_product _ _ _ hp hl).eqSymm.eqTrans
      ((get_congr _ _ _ right).eqTrans (get_identity _ hp hl))
  · exact (get_product _ _ _ hp hl).eqSymm.eqTrans
      ((get_congr _ _ _ left).eqTrans (get_identity _ hp hl))

theorem belongs_of_valid (hp : Γ ⊢[PRAAx] le two p) (h : Γ ⊢[PRAAx] valid p d f a) :
    Γ ⊢[PRAAx] belongs p d f a := by
  refine .andI (lt_congr (.eqRefl _) (limit_flat _ _ _) h.andE₁) (permute_all _ _ _ _ hp ?_)
  unfold regular regularAt
  ipra_enter [hl,hv,zeroed] with [hp,h] using [subst_valid,subst_vanishes]
  have z := kernel_image _ _ _ _ _ hp zeroed
  apply Coded.act_injective hp (Coded.Tuple.get_unit h hl) hv
    (pw_one_le (le_trans Common.one_le_two hp) _)
  exact (code_act _ _ _ _ hp).eqTrans (z.eqTrans (code_act _ _ _ _ hp).eqSymm)

theorem belongs_iff_valid (f a : PTm n)
    (hp : Γ ⊢[PRAAx] le two p) (hd : Γ ⊢[PRAAx] le one d) :
    Γ ⊢[PRAAx] Fm.iff (belongs p d f a) (valid p d f a) :=
  .andI (.impI (valid_of_belongs hp.wk hd.wk .hyp0)) (.impI (belongs_of_valid hp.wk .hyp0))

theorem code_identity (f : PTm n) (hp : Γ ⊢[PRAAx] le two p) (hd : Γ ⊢[PRAAx] le one d) :
    Γ ⊢[PRAAx] Coded.Tuple.origin p d f ≐ identity p d f := by
  refine digit_ext (Coded.Tuple.size_pos d (le_trans Common.one_le_two hp))
    (Coded.Tuple.origin_valid d f hp).andE₁
    (lt_congr (.eqRefl _) (limit_flat _ _ _).eqSymm (identity_lt _ _ _ hp hd)) ?_
  ipra_enter [hl] with [hp] using [subst_digit,Coded.subst_size,Coded.Tuple.subst_origin,subst_identity]
  exact (Coded.Tuple.origin_get _ hp hl).eqTrans (get_identity _ hp hl).eqSymm

theorem code_product (hp : Γ ⊢[PRAAx] le two p) (hd : Γ ⊢[PRAAx] le one d)
    (ha : Γ ⊢[PRAAx] valid p d f a) (hb : Γ ⊢[PRAAx] valid p d f b) :
    Γ ⊢[PRAAx] Coded.Tuple.translate false p d f a b ≐ product p d f a b := by
  have pos := le_trans Common.one_le_two hp
  refine digit_ext (Coded.Tuple.size_pos d pos)
    (Coded.Tuple.translate_valid false hp ha hb).andE₁
    (lt_congr (.eqRefl _) (limit_flat _ _ _).eqSymm (product_lt _ _ _ _ _ hp hd)) ?_
  ipra_enter [hl] with [hp,pos] using [subst_digit,Coded.subst_size,Coded.Tuple.subst_translate,subst_product]
  exact (Coded.Tuple.translate_get false _ _ _ pos hl).eqTrans (get_product _ _ _ hp hl).eqSymm

theorem code_relative (h : Γ ⊢[PRAAx] field p d)
    (ha : Γ ⊢[PRAAx] valid p d f a) (hb : Γ ⊢[PRAAx] valid p d f b) :
    Γ ⊢[PRAAx] Coded.Tuple.translate true p d f a b ≐ product p d f (reciprocal p d f a) b := by
  have hp := h.andE₁
  have hd := h.andE₂.andE₁
  have v := Coded.Tuple.translate_valid true hp ha hb
  have left := (code_product hp hd ha v).eqSymm.eqTrans (Coded.Tuple.undo true hp ha hb)
  have inv := right_inverse _ _ _ _ hp hd (belongs_of_valid hp ha).andE₂
  have right := (product_assoc _ _ _ _ _ _ hp hd).eqSymm.eqTrans
    ((product_congr _ _ _ inv (.eqRefl b)).eqTrans (left_identity _ _ _ _ hp hd (belongs_of_valid hp hb).andE₁))
  exact cancel_left _ _ _ _ _ _ hp hd (belongs_of_valid hp ha).andE₂
    (belongs_of_valid hp v).andE₁ (product_lt _ _ _ _ _ hp hd) (left.eqTrans right.eqSymm)

#print axioms belongs_iff_valid
#print axioms code_identity
#print axioms code_product
#print axioms code_relative

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadSingular
