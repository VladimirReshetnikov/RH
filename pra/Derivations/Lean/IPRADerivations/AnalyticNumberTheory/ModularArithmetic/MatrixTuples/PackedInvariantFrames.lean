import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.MatrixTuples.PackedFrameSearch
import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.MatrixTuples.PackedHorizontalRestriction

/-! # Counting split frames with a specified invariant action -/

set_option autoImplicit false
set_option maxHeartbeats 650000

namespace LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic.PackedRectangle

open_ipra exports
open LeanProofs.IPRA.Foundations.FilteredEnumeration
  (rank keepNonzero keepNonzero_of of_keepNonzero rank_succ rank_zero)
open LeanProofs.IPRA.Foundations.BoundedReflection (one_ne_zero)

variable {n : ℕ} {Γ : List (Fm PTm n)} {p t d k T B M : PTm n}

private def splitBody : PTm 2 :=
  frameTest (fstT (var 1)) (fstT (sndT (var 1))) (sndT (sndT (var 1))) (var 0)

def frameBody := keepNonzero homTest splitBody

def frameData (p t d k T B : PTm n) :=
  pairT (homData p t (d*k) T (copies p d k B)) (shape p t (d*k))

def frameCount (p t d k T B : PTm n) := rank frameBody (size p t (d*k)) (frameData p t d k T B)

ipra_subst frameData [subst_homData,subst_copies,subst_shape]
ipra_subst frameCount [rank,subst_size,subst_frameData]

private theorem splitBody_at (p t l M : PTm n) :
    Γ ⊢[PRAAx] inst2 splitBody M (shape p t l) ≐ frameTest p t l M := by
  unfold shape
  ipra_eval [splitBody,subst_frameTest]

theorem frameBody_of (e : Γ ⊢[PRAAx] mul p t t (d*k) T M ≐ mul p t (d*k) (d*k) M (copies p d k B))
    (h : Γ ⊢[PRAAx] frameTest p t (d*k) M ≐ one) :
    Γ ⊢[PRAAx] neg (inst2 frameBody M (frameData p t d k T B) ≐ zero) := by
  have a := (splitBody_at _ _ _ _).eqTrans h
  exact keepNonzero_of (homTest_of_mul e) (.impI (one_ne_zero _ (a.wk.eqSymm.eqTrans .hyp0)))

theorem of_frameBody (h : Γ ⊢[PRAAx] neg (inst2 frameBody M (frameData p t d k T B) ≐ zero)) :
    Γ ⊢[PRAAx] (mul p t t (d*k) T M ≐ mul p t (d*k) (d*k) M (copies p d k B)) ⋏
      frameTest p t (d*k) M ≐ one := by
  have a := of_keepNonzero h
  exact .andI (mul_of_homTest a.andE₁)
    (.orE (frameTest_cases _ _ _ _) (.botE _ (a.andE₂.wk.impE ((splitBody_at _ _ _ _).eqTrans .hyp0))) .hyp0)

theorem width_zero {l : PTm n} (h : Γ ⊢[PRAAx] lt M (size p t l)) (e : Γ ⊢[PRAAx] l ≐ zero) :
    Γ ⊢[PRAAx] M ≐ zero := by
  have a := (congrAp2 powF e (.eqRefl (pw p t))).eqTrans (pw_zero _)
  exact le_antisymm (Order.le_of_lt_succ (lt_congr (.eqRefl _) a h)) (zero_le _)

theorem frame_empty (t d T B : PTm n) (hp : Γ ⊢[PRAAx] le one p) :
    Γ ⊢[PRAAx] neg (inst2 frameBody zero (frameData p t d zero T B) ≐ zero) := by
  refine frameBody_of ((mul_zero _ _ _ _ hp).eqTrans (zero_mul_matrix _ _ _ _ hp).eqSymm)
    (frameTest_of (zero_lt _ _ hp) ?_)
  exact (mul_zero _ _ _ _ hp).eqTrans (width_zero (unit_lt _ hp) (IPRA.mul_zero _)).eqSymm

theorem frameCount_zero (t d T B : PTm n) (hp : Γ ⊢[PRAAx] le one p) :
    Γ ⊢[PRAAx] frameCount p t d zero T B ≐ one := by
  have a := (congrAp2 powF (IPRA.mul_zero (Γ := Γ) d) (.eqRefl (pw p t))).eqTrans (pw_zero _)
  exact (congrAp2 _ a (.eqRefl _)).eqTrans ((rank_succ _ _ _).eqTrans
    ((congrAdd (rank_zero _ _) (sg_of_ne (frame_empty _ _ _ _ hp))).eqTrans (zero_add _)))

#print axioms frameCount_zero

end LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic.PackedRectangle
