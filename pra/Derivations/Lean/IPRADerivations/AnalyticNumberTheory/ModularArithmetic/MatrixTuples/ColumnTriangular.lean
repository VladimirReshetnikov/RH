import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.MatrixTuples.PackedTriangular
import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.MatrixTuples.ColumnCopies

/-! # The triangular form of a block code extending a direct sum -/

set_option autoImplicit false
set_option maxHeartbeats 570000

namespace LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic.ColumnFrames

open_ipra exports
open LeanProofs.IPRA.AnalyticNumberTheory.GRH (word_ext coef_zero_word)
open LeanProofs.IPRA.Foundations.RuntimePermutationWords (digit subst_digit)
open PackedRectangle (copies subst_copies vertical subst_vertical vertical_lt vertical_column
  triangular)

variable {n : ℕ} {Γ : List (Fm PTm n)} {p d b r : PTm n}

theorem initial_copies (B : PTm n) (hp : Γ ⊢[PRAAx] le two p)
    (hd : Γ ⊢[PRAAx] le one d) (hb : Γ ⊢[PRAAx] le b r) :
    Γ ⊢[PRAAx] initial p (d*r) (copiesMatrix p d r B) (d*b) ≐
      vertical p (d*b) (monus (d*r) (d*b)) (d*b) (copies p d b B) zero := by
  have hi := mul_le_mul_left d hb
  have h := le_trans Common.one_le_two hp
  have e : Γ ⊢[PRAAx] Fm.all (lt (var 0) (Syn.shift (d*b)) ⟶
      digit (Syn.shift (pw p (d*r))) (Syn.shift (initial p (d*r) (copiesMatrix p d r B) (d*b))) (var 0) ≐
      digit (Syn.shift (pw p (d*r))) (Syn.shift
        (vertical p (d*b) (monus (d*r) (d*b)) (d*b) (copies p d b B) zero)) (var 0)) := by
    ipra_enter [hj] with [hp,hd,hb,hi,h] using
      [subst_digit,subst_initial,subst_copiesMatrix,subst_vertical,subst_copies]
    refine (initial_digit _ hp hi hj).eqTrans ((copies_column _ hp hd hb hj).eqTrans ?_)
    exact ((vertical_column _ _ h (eq_add_of_le hi) hj).eqTrans
      ((congrAdd (mul_eq_zero_of_left (coef_zero_word (pw_one_le h _) _)) (.eqRefl _)).eqTrans
        (zero_add _))).eqSymm
  exact word_ext (pw_one_le h _) (initial_lt _ _ _ hp)
    (vertical_lt _ _ _ h (eq_add_of_le hi)) (e.allOpen.wk.impE .hyp0)

theorem blockCode_copies (B T X : PTm n) (hp : Γ ⊢[PRAAx] le two p)
    (hd : Γ ⊢[PRAAx] le one d) (hb : Γ ⊢[PRAAx] le b r) :
    Γ ⊢[PRAAx] blockCode p (d*r) (d*b) (copiesMatrix p d r B) T X ≐
      triangular p (d*r) (d*b) (monus (d*r) (d*b)) (copies p d b B) X T := by
  unfold blockCode
  ipra_rw [initial_copies B hp hd hb] using [Foundations.RuntimeWordAppend.subst_append]

#print axioms blockCode_copies

end LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic.ColumnFrames
