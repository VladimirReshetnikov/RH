import IPRADerivations.Combinatorics.FrameMoments.WeightedFrames

/-! # Reduction to the last frame moment -/

set_option autoImplicit false
set_option maxHeartbeats 690000

namespace LeanProofs.IPRA.Combinatorics.FrameMoments

open_ipra exports

variable {n : ℕ} {Γ : List (Fm PTm n)} {q r M x j : PTm n} {f : ZB} {t : PTm 2}

/-- The weighted j-frame counts vanish for 1 ≤ j < r. -/
def vanishing (f : ZB) (t : PTm 2) (q r M x : PTm n) :=
  Fm.all (lt (var 0) (Syn.shift r) ⟶ le one (var 0) ⟶
    ZT.eq (total false f t (Syn.shift q) (Syn.shift r) (var 0) (Syn.shift M) (Syn.shift x))
      (ZT.ofNat zero))

ipra_subst vanishing [Syn.shift_subst,Syn.subst_shift,ZT.subst_eq,ZT.subst_ofNat,subst_total]

theorem vanishing_at (h : Γ ⊢[PRAAx] vanishing f t q r M x)
    (hj : Γ ⊢[PRAAx] lt j r) (hp : Γ ⊢[PRAAx] le one j) :
    Γ ⊢[PRAAx] ZT.eq (total false f t q r j M x) (ZT.ofNat zero) := by
  unfold vanishing at h
  ipra_elim h at j with [hj,hp] using [ZT.subst_eq,ZT.subst_ofNat,subst_total]

theorem below (h : Γ ⊢[PRAAx] vanishing f t q r M x) (hj : Γ ⊢[PRAAx] lt j r) :
    Γ ⊢[PRAAx] ZT.eq (total true f t q r (succ j) M x) (ZT.ofNat zero) := by
  ipra_induct_upto j using [ZT.subst_eq,ZT.subst_ofNat,subst_total]
  · apply ZT.derive
    rw [total_first]
    simp
  ipra_step [ih,hi] with [h,hj] using [InductTactics.ztShift,ZT.subst_eq,ZT.subst_ofNat,
    subst_total,subst_vanishing]
  have z := vanishing_at h (lt_of_le_of_lt hi hj) (Common.one_le_succ _)
  apply ZT.derive
  rw [total_next,ZT.toZ_eq ih,ZT.toZ_eq z]
  simp

private theorem through (h : Γ ⊢[PRAAx] vanishing f t q r M x) (hr : Γ ⊢[PRAAx] le one r)
    (hj : Γ ⊢[PRAAx] j ≐ r) :
    Γ ⊢[PRAAx] ZT.eq (total true f t q r j M x) (ZT.ofNat zero) := by
  have e := Common.pos_of_one_le hr
  ipra_rw [hj.eqTrans e] using [ZT.subst_eq,subst_total]
  exact below h (Common.pred_lt e)

theorem last_only (h : Γ ⊢[PRAAx] vanishing f t q r M x) (hr : Γ ⊢[PRAAx] le one r) :
    ZT.toZ Γ (total true f t q r (succ r) M x) =
      ZT.toZ Γ (factor q r r) * ZT.toZ Γ (total false f t q r r M x) := by
  rw [total_next,ZT.toZ_eq (through h hr (.eqRefl r))]
  simp

#print axioms last_only

end LeanProofs.IPRA.Combinatorics.FrameMoments
