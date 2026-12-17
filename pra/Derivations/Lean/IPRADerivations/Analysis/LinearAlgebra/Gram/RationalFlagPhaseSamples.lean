import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalPhaseProducts
import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalFlagReversal

/-! # From a motion of the sampled columns to flag cancellation

The amplitude is a sum of paired columns. Under a motion of the flags
with half-turn discrepancy, the permutation, phase indices and sample
isometries may all depend on the motion. -/

set_option autoImplicit false
set_option maxHeartbeats 1600000
set_option maxRecDepth 30000

namespace LeanProofs.IPRA.Analysis.RationalTailSystem

open_ipra
open RationalBlockTriangular (subst_matNeg)
open RationalGreedySubspaceSelection (matSum subst_matSum)
open RationalMatrixAlgebra
open RationalMatrixFamilies (reversed_value)
open RationalNegacyclic (data subst_data products sampleMoves subst_sampleMoves reverses_products)

variable {n : ℕ} {Γ : List (Fm PTm n)} {G X Y T i p q : PTm 2}
variable {N b d m x E a H A B u j s h M U V W : PTm n}

def amplitude (G X Y : PTm 2) (N b d m x : PTm n) :=
  matSum (products G X Y) N (data b d m x) m

ipra_subst amplitude [subst_matSum,subst_data]

def sampleFlip (G X Y T i p q : PTm 2) (N b d m x : PTm n) :=
  Fm.ex (sampleMoves G X Y T i p q (Syn.shift N) (Syn.shift b) (Syn.shift d) (Syn.shift m)
    (Syn.shift x) (var 0))

ipra_subst sampleFlip [Syn.shift_subst,Syn.subst_shift,subst_sampleMoves]

def sampleAction (G X Y T i p q : PTm 2) (N b d m x E a H A B u j h : PTm n) :=
  let S := fun t : PTm n => Syn.shift (Syn.shift (Syn.shift t))
  Fm.all (Fm.all (Fm.all
    (jointMotion (S E) (S a) (S H) (S A) (S B) (var 2) (var 1) (var 0) (S u) (S j) (S h) ⟶
      signDifference (S A) (S B) (var 2) (var 1) (S u*S h) (S j*S h) (S h) ⟶
      sampleFlip G X Y T i p q (S N) (S b) (S d) (S m) (S x))))

ipra_subst sampleAction [Syn.shift_subst,Syn.subst_shift,subst_jointMotion,subst_signDifference,
  subst_sampleFlip]

def sampleActions (G X Y T i p q : PTm 2) (N b d m x E a H A B u s h : PTm n) :=
  Fm.all (lt (var 0) (Syn.shift s) ⟶
    sampleAction G X Y T i p q (Syn.shift N) (Syn.shift b) (Syn.shift d) (Syn.shift m)
      (Syn.shift x) (Syn.shift E) (Syn.shift a) (Syn.shift H) (Syn.shift A) (Syn.shift B)
      (Syn.shift u) (var 0) (Syn.shift h))

ipra_subst sampleActions [Syn.shift_subst,Syn.subst_shift,subst_sampleAction]

theorem flip_of_motion (law : Γ ⊢[PRAAx] sampleAction G X Y T i p q N b d m x E a H A B u j h)
    (move : Γ ⊢[PRAAx] jointMotion E a H A B U V W u j h)
    (sign : Γ ⊢[PRAAx] signDifference A B U V (u*h) (j*h) h) :
    Γ ⊢[PRAAx] sampleFlip G X Y T i p q N b d m x := by
  ipra_elims law at [U,V,W] with [move,sign] using [sampleAction,subst_jointMotion,
    subst_signDifference,subst_sampleFlip]

theorem twist_of_samples (value : Γ ⊢[PRAAx] matEq M (amplitude G X Y N b d m x) m m)
    (law : Γ ⊢[PRAAx] sampleAction G X Y T i p q N b d m x E a H A B u j h) :
    Γ ⊢[PRAAx] signTwistAt E a H A B u j h M m := by
  unfold signTwistAt
  ipra_enter [move,sign] with [value,law] using [subst_matEq,subst_amplitude,subst_sampleAction,
    subst_jointMotion,subst_signDifference,subst_matNeg]
  have flip := flip_of_motion law move sign
  unfold sampleFlip at flip
  ipra_obtain steps := flip with [value] using [subst_matEq,subst_matNeg,subst_amplitude,
    subst_sampleMoves]
  exact reversed_value value (reverses_products steps)

theorem twists_of_samples (value : Γ ⊢[PRAAx] matEq M (amplitude G X Y N b d m x) m m)
    (laws : Γ ⊢[PRAAx] sampleActions G X Y T i p q N b d m x E a H A B u s h) :
    Γ ⊢[PRAAx] signTwists E a H A B u s h M m := by
  have rows := laws.allOpen
  unfold signTwists
  ipra_enter [pos] with [value] using [subst_matEq,subst_amplitude,subst_signTwistAt]
  exact twist_of_samples value (rows.wk.impE pos)

#print axioms flip_of_motion
#print axioms twist_of_samples
#print axioms twists_of_samples

end LeanProofs.IPRA.Analysis.RationalTailSystem
