import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.MatrixTuples.PackedPrefixProduct
import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.MatrixTuples.PackedPerturbation
import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.MatrixTuples.ColumnPackedAction
import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.MatrixTuples.ColumnCopies
import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.MatrixTuples.ColumnIntertwining

/-! # Packed rectangular products on a prefix of a tuple basis

For a direct sum of blocks, intertwining on an initial segment of
complete blocks is an equality of two rectangular matrix products. -/

set_option autoImplicit false
set_option maxHeartbeats 690000

namespace LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic.ColumnFrames

open_ipra exports
open LeanProofs.IPRA.AnalyticNumberTheory.GRH (word_ext)
open LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadSingular
  (volume subst_volume act subst_act product subst_product product_column)
open LeanProofs.IPRA.Foundations.RuntimePermutationWords (digit subst_digit)
open PackedRectangle (mul subst_mul mul_eq column_mul mul_lt copies subst_copies)

variable {n : ℕ} {Γ : List (Fm PTm n)} {p N i G d b r : PTm n}

theorem act_code (u : PTm n) (hp : Γ ⊢[PRAAx] le two p) (hn : Γ ⊢[PRAAx] le one N)
    (hg : Γ ⊢[PRAAx] lt G (volume p N one)) :
    Γ ⊢[PRAAx] act p N G zero u ≐ mul p N N one (code p N G) u := by
  refine Prf.eqTrans ?_ (packed_act _ _ _ hp)
  ipra_rw [matrix_code hp hn hg] using [subst_act]

theorem packed_product_left (M : PTm n) (hp : Γ ⊢[PRAAx] le two p)
    (hn : Γ ⊢[PRAAx] le one N) (hi : Γ ⊢[PRAAx] le i N)
    (hg : Γ ⊢[PRAAx] lt G (volume p N one)) :
    Γ ⊢[PRAAx] initial p N (product p N one G (matrix p N M)) i ≐
      mul p N N i (code p N G) M := by
  have h := le_trans Common.one_le_two hp
  have e : Γ ⊢[PRAAx] Fm.all (lt (var 0) (Syn.shift i) ⟶
      digit (Syn.shift (pw p N)) (Syn.shift (initial p N (product p N one G (matrix p N M)) i)) (var 0) ≐
      digit (Syn.shift (pw p N)) (Syn.shift (mul p N N i (code p N G) M)) (var 0)) := by
    ipra_enter [hj] with [hp,hn,hi,hg,h] using
      [subst_digit,subst_initial,subst_product,subst_matrix,subst_code,subst_volume,subst_mul]
    have hm := lt_of_lt_of_le hj hi
    refine (initial_digit _ hp hi hj).eqTrans ((product_column _ _ _ _ _ _ _ hp (le_refl one) hm).eqTrans ?_)
    exact (act_code _ hp hn hg).eqTrans ((mul_eq _ _ _ _ (.eqRefl _) (matrix_at _ hp hm)).eqTrans
      (column_mul _ _ _ _ h hj).eqSymm)
  exact word_ext (pw_one_le h _) (initial_lt _ _ _ hp) (mul_lt _ _ _ _ _ h) (e.allOpen.wk.impE .hyp0)

theorem packed_product_copies (M B : PTm n) (hp : Γ ⊢[PRAAx] le two p)
    (hd : Γ ⊢[PRAAx] le one d) (hb : Γ ⊢[PRAAx] le b r) :
    Γ ⊢[PRAAx] initial p (d*r) (product p (d*r) one (matrix p (d*r) M)
      (copiesMatrix p d r B)) (d*b) ≐ mul p (d*r) (d*b) (d*b) M (copies p d b B) := by
  have h := le_trans Common.one_le_two hp
  have hi := mul_le_mul_left d hb
  have e : Γ ⊢[PRAAx] Fm.all (lt (var 0) (Syn.shift (d*b)) ⟶
      digit (Syn.shift (pw p (d*r))) (Syn.shift (initial p (d*r)
        (product p (d*r) one (matrix p (d*r) M) (copiesMatrix p d r B)) (d*b))) (var 0) ≐
      digit (Syn.shift (pw p (d*r))) (Syn.shift (mul p (d*r) (d*b) (d*b) M (copies p d b B))) (var 0)) := by
    ipra_enter [hj] with [hp,hd,hb,hi,h] using
      [subst_digit,subst_initial,subst_product,subst_matrix,subst_copiesMatrix,subst_copies,subst_mul]
    have hm := lt_of_lt_of_le hj hi
    refine (initial_digit _ hp hi hj).eqTrans ((product_column _ _ _ _ _ _ _ hp (le_refl one) hm).eqTrans ?_)
    refine (packed_act _ _ _ hp).eqTrans ((mul_eq _ _ _ _ (.eqRefl _) (copies_column _ hp hd hb hj)).eqTrans ?_)
    exact (PackedRectangle.mul_short _ _ h hi (PackedRectangle.column_lt _ _ _ h)).eqTrans
      (column_mul _ _ _ _ h hj).eqSymm
  exact word_ext (pw_one_le h _) (initial_lt _ _ _ hp) (mul_lt _ _ _ _ _ h) (e.allOpen.wk.impE .hyp0)

theorem packed_intertwines (M B : PTm n) (hp : Γ ⊢[PRAAx] le two p)
    (hd : Γ ⊢[PRAAx] le one d) (hn : Γ ⊢[PRAAx] le one (d*r))
    (hb : Γ ⊢[PRAAx] le b r) (hg : Γ ⊢[PRAAx] lt G (volume p (d*r) one)) :
    Γ ⊢[PRAAx] intertwines p (d*r) G (copiesMatrix p d r B) (d*b) M ≐
      eqb (mul p (d*r) (d*r) (d*b) (code p (d*r) G) M) (mul p (d*r) (d*b) (d*b) M (copies p d b B)) :=
  Common.congrEqb (packed_product_left _ hp hn (mul_le_mul_left d hb) hg)
    (packed_product_copies _ _ hp hd hb)

#print axioms packed_intertwines

end LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic.ColumnFrames
