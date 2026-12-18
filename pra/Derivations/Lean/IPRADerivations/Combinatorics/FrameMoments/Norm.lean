import IPRADerivations.Combinatorics.FrameMoments.Profile
import IPRADerivations.Combinatorics.FrameMoments.Vanishing
import IPRADerivations.Core.IntCancel

/-! # The square norm determined by vanishing frame moments

For a family with the primary weight profile, only its top weighted
frame count contributes to its square norm. The identity is expressed
with a natural multiplier to avoid division. -/

set_option autoImplicit false
set_option maxHeartbeats 680000

namespace LeanProofs.IPRA.Combinatorics.FrameMoments

open_ipra exports
open LeanProofs.IPRA.Foundations
open LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic.ColumnFrames (reduced reduced_last)

variable {n : ℕ} {Γ : List (Fm PTm n)} {q r M m x : PTm n} {f : ZB} {t : PTm 2}

theorem sign_square (j : PTm n) :
    Γ ⊢[PRAAx] ZT.eq (sign j * sign j) (ZT.ofNat one) := by
  ipra_induct j using [ZT.subst_eq,ZT.subst_ofNat,ZT.subst_mul,subst_sign]
  · apply ZT.derive
    simp [sign_zero]
  ipra_step [ih] using [ZT.subst_eq,ZT.subst_ofNat,ZT.subst_mul,subst_sign]
  apply ZT.derive
  rw [ZT.toZ_mul,sign_succ,_root_.neg_mul_neg]
  exact (ZT.toZ_mul _ _).symm.trans (ZT.toZ_eq ih)

private theorem sign_step {j : PTm n} (h : Γ ⊢[PRAAx] r ≐ succ j) :
    ZT.toZ Γ (sign r) = -ZT.toZ Γ (sign j) := by
  have e : Γ ⊢[PRAAx] ZT.eq (sign r) (sign (succ j)) := by
    ipra_rw [h] using [ZT.subst_eq,subst_sign]
    exact ZT.derive rfl
  exact (ZT.toZ_eq e).trans (sign_succ j)

theorem last_factor (q m : PTm n) (hr : Γ ⊢[PRAAx] le one r) :
    ZT.toZ Γ (factor q r r) * ZT.toZ Γ (ZT.ofNat m * alternatingProduct q (pred r)) =
      ZT.toZ Γ (ZT.ofNat (reduced q (pred r)) * ZT.ofNat (r*m)) := by
  have e := ZT.toZ_eq (sign_square (Γ := Γ) (pred r))
  simp only [ZT.toZ_mul,ZT.toZ_ofNat,Q.mk_one,map_one] at e
  simp only [factor,coefficient,if_true,alternatingProduct,ZT.toZ_mul,ZT.toZ_neg,ZT.toZ_ofNat,
    sign_step (Common.pos_of_one_le hr),natEq (tail_full _ _),Q.mk_one,map_one,Q.mk_mul,map_mul]
  linear_combination Groth.ι (Q.mk Γ (reduced q (pred r))) * Groth.ι (Q.mk Γ r) * Groth.ι (Q.mk Γ m) * e

/-- If the weighted j-frame counts vanish below the top and the top
count is m times the weight at height r, the norm is r m / (q^r − 1).
The enumeration bound M can include extra zero-weight terms. -/
theorem norm_of_moments (hq : Γ ⊢[PRAAx] le two q) (hr : Γ ⊢[PRAAx] le one r)
    (hs : Γ ⊢[PRAAx] profile f t q r M x)
    (hz : Γ ⊢[PRAAx] vanishing f t q r M x)
    (ht : Γ ⊢[PRAAx] ZT.eq (total false f t q r r M x) (ZT.ofNat m * alternatingProduct q (pred r))) :
    Γ ⊢[PRAAx] ZT.eq (ZT.ofNat (monus (pw q r) one) * (SignedGram.square f).sum M x)
      (ZT.ofNat (r*m)) := by
  apply zt_mul_eq_cancel_nat_left (reduced_positive (pred r) hq)
  apply ZT.derive
  have eq := total_square hq hs
  rw [last_only hz hr,ZT.toZ_eq ht,last_factor q m hr] at eq
  rw [eq,ZT.toZ_mul,ZT.toZ_mul,ZT.toZ_ofNat,ZT.toZ_ofNat,ZT.toZ_ofNat,
    natEq (reduced_last q hr),Q.mk_mul,map_mul,_root_.mul_assoc]

#print axioms norm_of_moments

end LeanProofs.IPRA.Combinatorics.FrameMoments
