import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalFlagSignTwist
import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalSignPermutation

/-! # Sign cancellation on a finite family of matrix contributions

Each common motion of phase one half may use a different permutation
of the summands. Only its existence in the arithmetic is needed. -/

set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option maxRecDepth 28000

namespace LeanProofs.IPRA.Analysis.RationalTailSystem

open_ipra
open RationalBlockTriangular (matNeg subst_matNeg)
open RationalGreedySubspaceSelection (matSum subst_matSum)
open RationalMatrixAlgebra
open RationalMatrixFamilies (reverses subst_reverses reversed_value)

variable {n : ℕ} {Γ : List (Fm PTm n)} {F p q : PTm 2} {N x M m E a H A B u s j h U V W : PTm n}

def reversal (F p q : PTm 2) (N x m : PTm n) :=
  Fm.ex (reverses F p q (Syn.shift N) (Syn.shift x) (Syn.shift m) (var 0))

def reversalAt (F p q : PTm 2) (N x m E a H A B u j h : PTm n) :=
  let S := fun X : PTm n => Syn.shift (Syn.shift (Syn.shift X))
  Fm.all (Fm.all (Fm.all
    (jointMotion (S E) (S a) (S H) (S A) (S B) (var 2) (var 1) (var 0) (S u) (S j) (S h) ⟶
      signDifference (S A) (S B) (var 2) (var 1) (S u*S h) (S j*S h) (S h) ⟶
      reversal F p q (S N) (S x) (S m))))

def reversals (F p q : PTm 2) (N x m E a H A B u s h : PTm n) :=
  Fm.all (lt (var 0) (Syn.shift s) ⟶
    reversalAt F p q (Syn.shift N) (Syn.shift x) (Syn.shift m) (Syn.shift E)
      (Syn.shift a) (Syn.shift H) (Syn.shift A) (Syn.shift B) (Syn.shift u) (var 0) (Syn.shift h))

ipra_subst reversal [Syn.shift_subst,Syn.subst_shift,subst_reverses]
ipra_subst reversalAt [Syn.shift_subst,Syn.subst_shift,subst_jointMotion,subst_signDifference,
  subst_reversal]
ipra_subst reversals [Syn.shift_subst,Syn.subst_shift,subst_reversalAt]

theorem reversal_of_motion (law : Γ ⊢[PRAAx] reversalAt F p q N x m E a H A B u j h)
    (move : Γ ⊢[PRAAx] jointMotion E a H A B U V W u j h)
    (sign : Γ ⊢[PRAAx] signDifference A B U V (u*h) (j*h) h) :
    Γ ⊢[PRAAx] reversal F p q N x m := by
  ipra_elims law at [U,V,W] with [move,sign] using [reversalAt,subst_jointMotion,
    subst_signDifference,subst_reversal]

theorem sign_of_reversal (value : Γ ⊢[PRAAx] matEq M (matSum F N x m) m m)
    (rev : Γ ⊢[PRAAx] reversal F p q N x m) :
    Γ ⊢[PRAAx] matEq M (matNeg M m m) m m := by
  unfold reversal at rev
  ipra_obtain flip := rev with [value] using [subst_matEq,subst_matNeg,subst_matSum,subst_reverses]
  exact reversed_value value flip

theorem twist_of_reversal (value : Γ ⊢[PRAAx] matEq M (matSum F N x m) m m)
    (law : Γ ⊢[PRAAx] reversalAt F p q N x m E a H A B u j h) :
    Γ ⊢[PRAAx] signTwistAt E a H A B u j h M m := by
  unfold signTwistAt
  ipra_enter [move,sign] with [value,law] using [subst_matEq,subst_matSum,subst_reversalAt,
    subst_jointMotion,subst_signDifference,subst_matNeg]
  exact sign_of_reversal value (reversal_of_motion law move sign)

theorem twists_of_reversals (value : Γ ⊢[PRAAx] matEq M (matSum F N x m) m m)
    (laws : Γ ⊢[PRAAx] reversals F p q N x m E a H A B u s h) :
    Γ ⊢[PRAAx] signTwists E a H A B u s h M m := by
  have rows := laws.allOpen
  unfold signTwists
  ipra_enter [pos] with [value] using [subst_matEq,subst_matSum,subst_signTwistAt]
  exact twist_of_reversal value (rows.wk.impE pos)

#print axioms reversal_of_motion
#print axioms sign_of_reversal
#print axioms twist_of_reversal
#print axioms twists_of_reversals

end LeanProofs.IPRA.Analysis.RationalTailSystem
