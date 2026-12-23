import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.MatrixTuples.PackedCopiesPrefix
import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.MatrixTuples.PackedShearSelectors

/-! # Restricting a direct sum to the first summands

The coordinate inclusion E of k complete blocks intertwines the
shorter and longer direct sums. Consequently a change within each
block restricts to exactly the same change on the first k blocks. -/

set_option autoImplicit false
set_option maxHeartbeats 780000

namespace LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic.PackedRectangle

open_ipra exports
open LeanProofs.IPRA.AnalyticNumberTheory.GRH (coef_congr coef_zero_word)
open LeanProofs.IPRA.Foundations.RuntimeWordAppend (digit_before)

variable {n : ℕ} {Γ : List (Fm PTm n)} {p N m b t k s d j A : PTm n}

theorem column_mul_headIn (hp : Γ ⊢[PRAAx] le two p) (hn : Γ ⊢[PRAAx] N ≐ b+t)
    (ha : Γ ⊢[PRAAx] lt A (size p m N)) (hj : Γ ⊢[PRAAx] lt j b) :
    Γ ⊢[PRAAx] column p m (mul p m N b A (headIn p b t)) j ≐ column p m A j :=
  (digit_before _ _ _ _ _ (pw_one_le (le_trans Common.one_le_two hp) m) hj).eqSymm.eqTrans
    (coef_congr (.eqRefl _) (horizontal_eta hp hn ha) (.eqRefl _))

theorem column_headIn_mul (hp : Γ ⊢[PRAAx] le two p) (hn : Γ ⊢[PRAAx] N ≐ b+t)
    (ha : Γ ⊢[PRAAx] lt A (size p b m)) (hj : Γ ⊢[PRAAx] lt j m) :
    Γ ⊢[PRAAx] column p N (mul p N b m (headIn p b t) A) j ≐ column p b A j := by
  have h := le_trans Common.one_le_two hp
  have e := (vertical_mul_right b m (unit p b) zero A h hn).eqTrans
    (vertical_eq _ _ _ _ (unit_mul hp ha) (zero_mul_matrix _ _ _ _ h))
  exact (coef_congr (.eqRefl _) e (.eqRefl _)).eqTrans ((vertical_column _ _ h hn hj).eqTrans
    ((congrAdd (mul_eq_zero_of_left (coef_zero_word (pw_one_le h t) _)) (.eqRefl _)).eqTrans
      (IPRA.zero_add _)))

theorem copies_headIn (B : PTm n) (hp : Γ ⊢[PRAAx] le two p)
    (hd : Γ ⊢[PRAAx] le one d) (hk : Γ ⊢[PRAAx] le k s) :
    let E := headIn p (d*k) (d*monus s k)
    Γ ⊢[PRAAx] mul p (d*s) (d*s) (d*k) (copies p d s B) E ≐
      mul p (d*s) (d*k) (d*k) E (copies p d k B) := by
  have h := le_trans Common.one_le_two hp
  have split := (congrMul (.eqRefl d) (eq_add_of_le hk)).eqTrans (IPRA.mul_add _ _ _)
  refine ext h (mul_lt _ _ _ _ _ h) (mul_lt _ _ _ _ _ h) ?_
  unfold agree sameColumn
  ipra_enter [hj,hi] with [hp,h,hd,hk,split] using [subst_entry,subst_mul,subst_headIn,subst_copies]
  refine (entry_digit _ _ h hi).eqTrans
    ((coef_congr (.eqRefl _) ?_ (.eqRefl _)).eqTrans (entry_digit _ _ h hi).eqSymm)
  exact (column_mul_headIn hp split (copies_lt _ _ _ h) hj).eqTrans
    ((copies_prefix _ h hd hk hj).eqTrans (column_headIn_mul hp split (copies_lt _ _ _ h) hj).eqSymm)

theorem mul_copies_headIn (m Y B : PTm n) (hp : Γ ⊢[PRAAx] le two p)
    (hd : Γ ⊢[PRAAx] le one d) (hk : Γ ⊢[PRAAx] le k s) :
    let E := headIn p (d*k) (d*monus s k)
    Γ ⊢[PRAAx] mul p m (d*s) (d*k) (mul p m (d*s) (d*s) Y (copies p d s B)) E ≐
      mul p m (d*k) (d*k) (mul p m (d*s) (d*k) Y E) (copies p d k B) := by
  have h := le_trans Common.one_le_two hp
  exact (mul_assoc _ _ _ _ _ _ _ h).eqTrans
    ((mul_eq _ _ _ _ (.eqRefl _) (copies_headIn B hp hd hk)).eqTrans (mul_assoc _ _ _ _ _ _ _ h).eqSymm)

#print axioms column_mul_headIn
#print axioms column_headIn_mul
#print axioms copies_headIn
#print axioms mul_copies_headIn

end LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic.PackedRectangle
