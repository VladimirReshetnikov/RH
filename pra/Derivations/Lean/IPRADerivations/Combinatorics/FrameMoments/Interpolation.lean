import IPRADerivations.Combinatorics.FrameMoments.AlternatingSums

/-! # The primary weight as a linear combination of frame counts

At height b+1 the plain alternating sum vanishes, and the first
moment is the common denominator times ∏_{i=1}^b (1−Q^i). -/

set_option autoImplicit false
set_option maxHeartbeats 690000

namespace LeanProofs.IPRA.Combinatorics.FrameMoments

open_ipra exports
open LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic.ColumnFrames
  (reduced subst_reduced reduced_zero reduced_succ)

variable {n : ℕ} {Γ : List (Fm PTm n)} {q r b : PTm n}

/-- Signed product through b, the weight of a primary kernel of dimension b+1. -/
def alternatingProduct (q b : PTm n) := sign b * ZT.ofNat (reduced q b)

ipra_subst alternatingProduct [ZT.subst_mul,ZT.subst_ofNat,subst_reduced,subst_sign]

theorem product_zero (q : PTm n) : ZT.toZ Γ (alternatingProduct q zero) = 1 := by
  unfold alternatingProduct
  rw [ZT.toZ_mul,sign_zero,ZT.toZ_ofNat,natEq (reduced_zero _)]
  simp

theorem product_next (b : PTm n) (hq : Γ ⊢[PRAAx] le two q) :
    ZT.toZ Γ (alternatingProduct q (succ b)) =
      (1-Groth.ι (Q.mk Γ (pw q (succ b))))*ZT.toZ Γ (alternatingProduct q b) := by
  have power := eq_add_of_le (pw_one_le (le_trans Common.one_le_two hq) (succ b))
  unfold alternatingProduct
  rw [ZT.toZ_mul,sign_succ,ZT.toZ_mul,ZT.toZ_ofNat,ZT.toZ_ofNat,natEq (reduced_succ _ _)]
  rw [natEq power]
  simp only [Q.mk_mul,Q.mk_one,Q.mk_add,map_add,map_mul,map_one]
  ring

private theorem start (hq : Γ ⊢[PRAAx] le two q) (hr : Γ ⊢[PRAAx] le one r) :
    Γ ⊢[PRAAx] ZT.eq (moment false q r one) (ZT.ofNat zero) ⋏
      ZT.eq (moment true q r one) (ZT.ofNat (reduced q r)*alternatingProduct q zero) := by
  have h : Γ ⊢[PRAAx] lt zero r := hr
  refine .andI (ZT.derive ?_) (ZT.derive ?_)
  · rw [moment_step false hq h]
    simp [update,moment_zero,natEq (pw_zero (Γ := Γ) q)]
  · rw [moment_step true hq h]
    simp [update,moment_zero,natEq (pw_zero (Γ := Γ) q),product_zero]

private theorem advance (hq : Γ ⊢[PRAAx] le two q) (hb : Γ ⊢[PRAAx] lt (succ b) r)
    (ih : Γ ⊢[PRAAx] ZT.eq (moment false q r (succ b)) (ZT.ofNat zero) ⋏
      ZT.eq (moment true q r (succ b)) (ZT.ofNat (reduced q r)*alternatingProduct q b)) :
    Γ ⊢[PRAAx] ZT.eq (moment false q r (succ (succ b))) (ZT.ofNat zero) ⋏
      ZT.eq (moment true q r (succ (succ b))) (ZT.ofNat (reduced q r)*alternatingProduct q (succ b)) := by
  refine .andI (ZT.derive ?_) (ZT.derive ?_)
  · rw [moment_step false hq hb]
    simp [update,ZT.toZ_eq ih.andE₁]
  · rw [moment_step true hq hb]
    simp only [update,if_true,ZT.toZ_add,ZT.toZ_mul,ZT.toZ_sub,ZT.toZ_eq ih.andE₁,
      ZT.toZ_eq ih.andE₂,ZT.toZ_ofNat,Q.mk_zero,map_zero,product_next _ hq]
    ring

theorem interpolation (hq : Γ ⊢[PRAAx] le two q) (hb : Γ ⊢[PRAAx] lt b r) :
    Γ ⊢[PRAAx] ZT.eq (moment false q r (succ b)) (ZT.ofNat zero) ⋏
      ZT.eq (moment true q r (succ b)) (ZT.ofNat (reduced q r)*alternatingProduct q b) := by
  ipra_induct_upto b (⟨trivial,trivial⟩) using [ZT.subst_eq,ZT.subst_ofNat,ZT.subst_mul,
    subst_reduced,subst_moment,subst_alternatingProduct]
  · exact start hq (le_trans (Common.one_le_succ _) hb)
  ipra_step [ih,hj] with [hq,hb] using [InductTactics.ztShift,ZT.subst_eq,ZT.subst_ofNat,ZT.subst_mul,
    subst_reduced,subst_moment,subst_alternatingProduct]
  exact advance hq (lt_of_le_of_lt hj hb) ih

#print axioms interpolation

end LeanProofs.IPRA.Combinatorics.FrameMoments
