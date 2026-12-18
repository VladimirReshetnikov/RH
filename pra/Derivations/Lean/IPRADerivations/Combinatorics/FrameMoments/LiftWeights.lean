import IPRADerivations.Combinatorics.FrameMoments.LiftCounts
import IPRADerivations.Combinatorics.PermutationUpdate

/-! # From cardinalities of successive kernels to signed updates

A height program t reads the index of an object and the pair of the
stage and a parameter. It represents a kernel of size Q^t. Only
cardinality comparisons enter the invariance and update tests. -/

set_option autoImplicit false
set_option maxHeartbeats 730000

namespace LeanProofs.IPRA.Combinatorics.FrameMoments

open_ipra exports
open LeanProofs.IPRA.AnalyticNumberTheory.WeightedMangoldt (pw_inj_exp)
open PermutationAverage (preserves invariant)

variable {n : ℕ} {Γ : List (Fm PTm n)} {M B Q j x y z u : PTm n} {t L p : PTm 2}

def height (t : PTm 2) (j x i : PTm n) := inst2 t i (pairT j x)

def primaryWeight (t : PTm 2) : ZB :=
  let a := alternatingProduct (fstT (sndT (var 1)))
    (pred (height t (fstT (var 1)) (sndT (sndT (var 1))) (var 0)))
  ⟨a.pos,a.neg⟩

ipra_subst height [subst_inst2]

theorem primary_at (t : PTm 2) (Q j x i : PTm n) :
    Γ ⊢[PRAAx] ZT.eq ((primaryWeight t).val i (pairT j (pairT Q x)))
      (alternatingProduct Q (pred (height t j x i))) := by
  change Γ ⊢[PRAAx] ZT.eq ((alternatingProduct (fstT (sndT (var 1)))
    (pred (height t (fstT (var 1)) (sndT (sndT (var 1))) (var 0)))).subst ![i,pairT j (pairT Q x)]) _
  simp only [subst_alternatingProduct,PTm.subst_pred,subst_height,subst_fstT,subst_sndT,
    Syn.subst_var,Matrix.cons_val_zero,Matrix.cons_val_one]
  ipra_rw [fst_pair,snd_pair,fst_pair,snd_pair] using [ZT.subst_eq,subst_alternatingProduct,subst_height]
  exact ZT.derive rfl

def sameSizes (t p : PTm 2) (M Q j x z : PTm n) :=
  Fm.all (lt (var 0) (Syn.shift M) ⟶
    pw (Syn.shift Q) (height t (Syn.shift j) (Syn.shift x) (var 0)) ≐
    pw (Syn.shift Q) (height t (Syn.shift j) (Syn.shift x) (inst2 p (var 0) (Syn.shift z))))

def fixedSizes (t p : PTm 2) (M B Q j x u : PTm n) :=
  Fm.all (lt (var 0) (Syn.shift B) ⟶
    sameSizes t p (Syn.shift M) (Syn.shift Q) (Syn.shift j) (Syn.shift x)
      (pairT (var 0) (pairT (Syn.shift j) (Syn.shift u))))

def transition (t L : PTm 2) (M Q j x y : PTm n) :=
  Fm.all (lt (var 0) (Syn.shift M) ⟶
    le one (height t (Syn.shift j) (Syn.shift x) (var 0)) ⋏
    liftCount (Syn.shift Q)
      (height t (Syn.shift j) (Syn.shift x) (var 0))
      (height t (succ (Syn.shift j)) (Syn.shift x) (var 0))
      (inst2 L (var 0) (pairT (Syn.shift j) (Syn.shift y))))

ipra_subst sameSizes [Syn.shift_subst,Syn.subst_shift,subst_height,subst_inst2]
ipra_subst fixedSizes [Syn.shift_subst,Syn.subst_shift,subst_sameSizes]
ipra_subst transition [Syn.shift_subst,Syn.subst_shift,subst_height,subst_inst2,subst_liftCount]

theorem primary_preserves {a : PTm n} (hq : Γ ⊢[PRAAx] le two Q)
    (h : Γ ⊢[PRAAx] sameSizes t p M Q j x (pairT a z)) :
    Γ ⊢[PRAAx] preserves (primaryWeight t) p M (pairT j (pairT Q x)) (pairT a z) := by
  unfold preserves
  unfold sameSizes at h
  ipra_enter [hi] with [hq]
  have e := pw_inj_exp hq (h.allOpen.wk.impE hi)
  simp only [Syn.shift,subst_pairT] at e
  apply ZT.derive
  rw [ZT.toZ_eq (primary_at _ _ _ _ _),ZT.toZ_eq (primary_at _ _ _ _ _)]
  exact product_congr _ (congrPred e)

theorem primary_invariant (hq : Γ ⊢[PRAAx] le two Q)
    (h : Γ ⊢[PRAAx] fixedSizes t p M B Q j x u) :
    Γ ⊢[PRAAx] invariant (primaryWeight t) p M B (pairT j (pairT Q x)) (pairT j u) := by
  unfold invariant
  unfold fixedSizes at h
  ipra_enter [ha] with [hq] using [PermutationAverage.subst_preserves]
  exact primary_preserves hq (h.allOpen.wk.impE ha)

theorem primary_update (hq : Γ ⊢[PRAAx] le two Q)
    (h : Γ ⊢[PRAAx] transition t L M Q j x y) :
    Γ ⊢[PRAAx] PermutationAverage.update (primaryWeight t) (primaryWeight t) L M
      (pairT j (pairT Q x)) (pairT (succ j) (pairT Q x)) (pairT j y) := by
  unfold PermutationAverage.update
  unfold transition at h
  ipra_enter [hi] with [hq]
  have a := h.allOpen.wk.impE hi
  simp only [Syn.shift] at a
  apply ZT.derive
  rw [ZT.toZ_eq (primary_at _ _ _ _ _),ZT.toZ_eq (lift_update hq a.andE₁ a.andE₂),
    ZT.toZ_mul,ZT.toZ_mul,ZT.toZ_eq (primary_at _ _ _ _ _)]

#print axioms primary_invariant
#print axioms primary_update

end LeanProofs.IPRA.Combinatorics.FrameMoments
