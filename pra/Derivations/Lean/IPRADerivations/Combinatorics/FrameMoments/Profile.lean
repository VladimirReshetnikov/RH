import IPRADerivations.Combinatorics.FrameMoments.WeightedFrames
import IPRADerivations.Foundations.SignedGram

/-! # Interpolation on the support of a signed family -/

set_option autoImplicit false
set_option maxHeartbeats 690000

namespace LeanProofs.IPRA.Combinatorics.FrameMoments

open_ipra exports
open LeanProofs.IPRA.Foundations
open LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic.ColumnFrames (reduced subst_reduced)

variable {n : ℕ} {Γ : List (Fm PTm n)} {q r b M x i : PTm n} {f : ZB} {t : PTm 2}

def profileAt (q r b : PTm n) (v : ZT n) :=
  ZT.eq v (ZT.ofNat zero) ⋎
    (le one b ⋏ le b r ⋏ ZT.eq v (alternatingProduct q (pred b)))

/-- The weight is zero off the support. On the support it is
the alternating product through the predecessor of the height. -/
def profile (f : ZB) (t : PTm 2) (q r M x : PTm n) :=
  Fm.all (lt (var 0) (Syn.shift M) ⟶
    profileAt (Syn.shift q) (Syn.shift r) (inst2 t (var 0) (Syn.shift x)) (f.val (var 0) (Syn.shift x)))

ipra_subst profileAt [ZT.subst_eq,ZT.subst_ofNat,subst_alternatingProduct]
ipra_subst profile [Syn.shift_subst,Syn.subst_shift,subst_profileAt,subst_inst2,ZB.subst_val]

theorem profile_at (h : Γ ⊢[PRAAx] profile f t q r M x) (hi : Γ ⊢[PRAAx] lt i M) :
    Γ ⊢[PRAAx] profileAt q r (inst2 t i x) (f.val i x) := by
  unfold profile at h
  ipra_elim h at i with [hi] using [subst_profileAt,ZB.subst_val,subst_inst2]

private theorem interpolate {j : PTm n} (hq : Γ ⊢[PRAAx] le two q)
    (e : Γ ⊢[PRAAx] b ≐ succ j) (hj : Γ ⊢[PRAAx] lt j r) :
    Γ ⊢[PRAAx] ZT.eq (moment true q r b) (ZT.ofNat (reduced q r)*alternatingProduct q j) := by
  ipra_rw [e] using [ZT.subst_eq,subst_moment]
  exact (interpolation hq hj).andE₂

theorem weighted_square {v : ZT n} (hq : Γ ⊢[PRAAx] le two q) (h : Γ ⊢[PRAAx] profileAt q r b v) :
    Γ ⊢[PRAAx] ZT.eq (v * moment true q r b) (ZT.ofNat (reduced q r) * ZT.sq v) := by
  unfold profileAt at h
  ipra_cases h as [off,on] with [hq]
  · apply ZT.derive
    simp [ZT.toZ_eq off]
  · have e := Common.pos_of_one_le on.andE₁
    have p := interpolate hq e (lt_of_lt_of_le (Common.pred_lt e) on.andE₂.andE₁)
    apply ZT.derive
    rw [ZT.toZ_mul,ZT.toZ_eq p,ZT.toZ_mul,ZT.toZ_mul,ZT.toZ_sq,ZT.toZ_eq on.andE₂.andE₂]
    ring

theorem total_square (hq : Γ ⊢[PRAAx] le two q) (h : Γ ⊢[PRAAx] profile f t q r M x) :
    ZT.toZ Γ (total true f t q r (succ r) M x) =
      ZT.toZ Γ (ZT.ofNat (reduced q r)) * ZT.toZ Γ ((SignedGram.square f).sum M x) := by
  unfold total
  refine SignedSumScale.sum_scale _ _ _ _ _ _ ?_
  ipra_enter [hi] with [hq,h] using [subst_profile,subst_reduced,subst_data]
  rw [SignedGram.square_at]
  apply ZT.derive
  rw [ZT.toZ_eq (weighted_at _ _ _ _ _ _ _ _)]
  exact ZT.toZ_eq (weighted_square hq (profile_at h hi))

#print axioms total_square

end LeanProofs.IPRA.Combinatorics.FrameMoments
