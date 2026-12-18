import IPRADerivations.Combinatorics.FrameMoments.WeightedFrames
import IPRADerivations.Foundations.SignedIncidence
import IPRADerivations.Core.IntCancel
import IPRADerivations.Core.SignedShift

/-! # Weighted frame moments by a rectangular incidence count

A row is an object of height t and signed weight f. The columns
enumerate possible completions. For each row of nonzero weight
there are E completions of each frame. For each column, summing
the weights of the incident rows gives a common value K. -/

set_option autoImplicit false
set_option maxHeartbeats 660000

namespace LeanProofs.IPRA.Combinatorics.FrameMoments

open_ipra exports
open LeanProofs.IPRA.Foundations
open SignedIncidence (rows column row_at constant_columns)

variable {n : ℕ} {Γ : List (Fm PTm n)} {q r j M N E x y : PTm n}
variable {f : ZB} {t : PTm 2} {A : PTm 3} {K : ZT n}

def rowCounts (f : ZB) (t : PTm 2) (A : PTm 3) (q j M N E x y : PTm n) :=
  Fm.all (lt (var 0) (Syn.shift M) ⟶
    ZT.eq (f.val (var 0) (Syn.shift x)) (ZT.ofNat zero) ⋎
    ap2 (sumF (rowB A)) (Syn.shift N) (pairT (var 0) (Syn.shift y)) ≐
      Syn.shift E * frames (Syn.shift q) (inst2 t (var 0) (Syn.shift x)) (Syn.shift j))

def columnWeights (f : ZB) (A : PTm 3) (M N x y : PTm n) (K : ZT n) :=
  Fm.all (lt (var 0) (Syn.shift N) ⟶
    ZT.eq (column f A (Syn.shift M) (var 0) (Syn.shift x) (Syn.shift y))
      (InductTactics.ztShift K))

ipra_subst rowCounts [Syn.shift_subst,Syn.subst_shift,ZT.subst_eq,ZT.subst_ofNat,
  ZB.subst_val,subst_inst2,subst_frames]

ipra_subst columnWeights [Syn.shift_subst,Syn.subst_shift,ZT.subst_eq,SignedIncidence.subst_column,
  InductTactics.ztShift_subst_up]

theorem rowCounts_at {i : PTm n} (h : Γ ⊢[PRAAx] rowCounts f t A q j M N E x y)
    (hi : Γ ⊢[PRAAx] lt i M) :
    Γ ⊢[PRAAx] ZT.eq (f.val i x) (ZT.ofNat zero) ⋎
      ap2 (sumF (rowB A)) N (pairT i y) ≐ E * frames q (inst2 t i x) j := by
  unfold rowCounts at h
  ipra_elim h at i with [hi] using [ZT.subst_eq,ZT.subst_ofNat,ZB.subst_val,subst_inst2,subst_frames]

theorem columnWeights_at (h : Γ ⊢[PRAAx] columnWeights f A M N x y K)
    (hj : Γ ⊢[PRAAx] lt j N) :
    Γ ⊢[PRAAx] ZT.eq (column f A M j x y) K := by
  unfold columnWeights at h
  ipra_elim h at j with [hj] using [ZT.subst_eq,SignedIncidence.subst_column,InductTactics.ztShift_subst_inst]

theorem row_totals (r : PTm n) (h : Γ ⊢[PRAAx] rowCounts f t A q j M N E x y) :
    ZT.toZ Γ (rows f A M N x y) =
      ZT.toZ Γ (ZT.ofNat E) * ZT.toZ Γ (total false f t q r j M x) := by
  unfold rows total
  refine SignedSumScale.sum_scale _ _ _ _ _ _ ?_
  ipra_enter [hi] using [subst_data]
  unfold rowCounts at h
  have a := h.allOpen.wk.impE hi
  simp only [Syn.shift] at a
  ipra_cases a as [off,on]
  · apply ZT.derive
    rw [row_at,ZT.toZ_mul,ZT.toZ_eq (weighted_at _ _ _ _ _ _ _ _)]
    simp [weighted,ZT.toZ_eq off]
  apply ZT.derive
  rw [row_at,ZT.toZ_mul,ZT.toZ_eq (weighted_at _ _ _ _ _ _ _ _)]
  simp only [weighted,Bool.false_eq_true,if_false,ZT.toZ_mul,ZT.toZ_ofNat,natEq on,Q.mk_mul,map_mul]
  ring

theorem incidence (r : PTm n) (h : Γ ⊢[PRAAx] rowCounts f t A q j M N E x y)
    (c : Γ ⊢[PRAAx] columnWeights f A M N x y K) :
    Γ ⊢[PRAAx] ZT.eq (ZT.ofNat E * total false f t q r j M x) (ZT.ofNat N * K) := by
  apply ZT.derive
  rw [ZT.toZ_mul,ZT.toZ_mul]
  exact (row_totals r h).symm.trans (constant_columns c)

theorem moment_vanish (r : PTm n) (he : Γ ⊢[PRAAx] le one E)
    (h : Γ ⊢[PRAAx] rowCounts f t A q j M N E x y)
    (c : Γ ⊢[PRAAx] columnWeights f A M N x y (ZT.ofNat zero)) :
    Γ ⊢[PRAAx] ZT.eq (total false f t q r j M x) (ZT.ofNat zero) := by
  apply zt_mul_eq_cancel_nat_left he
  apply ZT.derive
  rw [ZT.toZ_eq (incidence r h c)]
  simp

theorem moment_top (he : Γ ⊢[PRAAx] E ≐ one)
    (h : Γ ⊢[PRAAx] rowCounts f t A q r M N E x y)
    (c : Γ ⊢[PRAAx] columnWeights f A M N x y (alternatingProduct q (pred r))) :
    Γ ⊢[PRAAx] ZT.eq (total false f t q r r M x) (ZT.ofNat N * alternatingProduct q (pred r)) := by
  apply ZT.derive
  rw [← ZT.toZ_eq (incidence r h c),ZT.toZ_mul,ZT.toZ_ofNat,natEq he]
  simp

#print axioms moment_vanish
#print axioms moment_top

end LeanProofs.IPRA.Combinatorics.FrameMoments
