import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.MatrixTuples.SpreadSingularGroup
import IPRADerivations.Combinatorics.WeightedTests.MatrixTupleDigits

/-! # The two encodings of a tuple act alike

The singularity test reads a matrix as one word of length d². The
simultaneous group reads d rows of length d. Their vector actions,
identity digits and product digits agree on the same raw word. -/

set_option autoImplicit false
set_option maxHeartbeats 750000
set_option maxRecDepth 17000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadSingular

open_ipra exports
open LeanProofs.IPRA.Combinatorics.WeightedTests.ResiduePivot
  hiding product_at
open Coded.Tuple (get subst_get get_lt)

variable {n : ℕ} {Γ : List (Fm PTm n)} {p d f l : PTm n}

theorem code_row (w l v i : PTm n) (hp : Γ ⊢[PRAAx] le one p) :
    Γ ⊢[PRAAx] rowValue p d w l v i ≐ dot p d (digit (pw p d) (get p d w l) i) v := by
  unfold rowValue dot
  apply sum_congr_bounded
  ipra_enter [hj] with [hp] using [subst_rowData,subst_digit,subst_get]
  refine (factor_at _ _ _ _ _ _ _).eqTrans ?_
  refine Prf.eqTrans ?_
    (LeanProofs.IPRA.Combinatorics.WeightedTests.ResiduePivot.product_at _ _ _ _).eqSymm
  exact congrMul (Coded.Tuple.flat_entry _ _ _ hp hj).eqSymm (.eqRefl _)

theorem code_act (d w l v : PTm n) (hp : Γ ⊢[PRAAx] le two p) :
    Γ ⊢[PRAAx] Coded.act p d (get p d w l) v ≐ act p d w l v := by
  have pos := le_trans Common.one_le_two hp
  refine digit_ext pos (Coded.act_lt _ _ _ pos) (act_lt _ _ _ _ _ hp) ?_
  ipra_enter [hi] with [hp,pos] using [subst_digit,subst_act,Coded.subst_act,subst_get]
  refine (Coded.act_at _ _ pos hi).eqTrans (Prf.eqTrans ?_ (act_digit _ _ _ _ _ _ hp hi).eqSymm)
  exact congrAp2 remF (code_row _ _ _ _ pos).eqSymm (.eqRefl _)

theorem get_identity (d : PTm n) (hp : Γ ⊢[PRAAx] le two p) (hl : Γ ⊢[PRAAx] lt l f) :
    Γ ⊢[PRAAx] get p d (identity p d f) l ≐ Coded.identity p d := by
  refine Coded.ext hp (get_lt _ _ _ (le_trans Common.one_le_two hp)) (Coded.identity_lt d hp) ?_
  unfold Coded.agrees
  ipra_enter [hv] with [hp,hl] using [subst_get,Coded.subst_act,subst_identity,Coded.subst_identity]
  exact (code_act _ _ _ _ hp).eqTrans
    ((identity_action _ _ _ _ _ hp hl hv).eqTrans (Coded.identity_act hp hv).eqSymm)

theorem get_product (d a b : PTm n) (hp : Γ ⊢[PRAAx] le two p) (hl : Γ ⊢[PRAAx] lt l f) :
    Γ ⊢[PRAAx] get p d (product p d f a b) l ≐ Coded.mul p d (get p d a l) (get p d b l) := by
  have pos := le_trans Common.one_le_two hp
  refine Coded.ext hp (get_lt _ _ _ pos) (Coded.mul_lt _ _ _ pos) ?_
  unfold Coded.agrees
  ipra_enter [_hv] with [hp,hl,pos] using [subst_get,Coded.subst_act,subst_product,Coded.subst_mul]
  refine (code_act _ _ _ _ hp).eqTrans ((composition _ _ _ _ _ _ _ hp hl).eqTrans ?_)
  refine Prf.eqTrans ?_ (Coded.mul_act _ _ _ _ pos).eqSymm
  exact ((code_act _ _ _ _ hp).eqTrans (image_congr _ _ _ _ (code_act _ _ _ _ hp))).eqSymm

#print axioms code_row
#print axioms code_act
#print axioms get_identity
#print axioms get_product

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadSingular
