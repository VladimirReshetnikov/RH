import IPRADerivations.Combinatorics.FrameMoments.ScaledFrames
import IPRADerivations.Combinatorics.BellPascalInversion
import IPRADerivations.Foundations.SignedSums

/-! # Alternating frame terms and their first moments

The flag w selects the coefficient (−1)^j or −j(−1)^j.
The two adjacent sums share a single update rule. -/

set_option autoImplicit false
set_option maxHeartbeats 580000

namespace LeanProofs.IPRA.Combinatorics.FrameMoments

open_ipra exports
open BellPascalInversion (ev od ev_succ od_succ ev_zero)
open LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic.ColumnFrames (reduced)

variable {n : ℕ} {Γ : List (Fm PTm n)} {q r b j : PTm n}

def sign (j : PTm n) : ZT n := ⟨ev j, od j⟩

def coefficient (w : Bool) (j : PTm n) :=
  if w then -(sign j * ZT.ofNat j) else sign j

def entry (w : Bool) (q r b j : PTm n) := coefficient w j * ZT.ofNat (scaled q r b j)

def update (w : Bool) (q b : PTm n) (current old base : ZT n) :=
  current + ZT.ofNat (pw q b) * ((if w then base else ZT.ofNat zero) - old)

ipra_subst sign [ev,od,par,ZT.subst,subst_ap1]

theorem subst_coefficient {m : ℕ} (σ : Fin n → PTm m) (w : Bool) (j : PTm n) :
    (coefficient w j).subst σ = coefficient w (Syn.subst σ j) := by
  cases w <;> simp [coefficient,subst_sign]

ipra_subst entry [subst_coefficient,subst_scaled,ZT.subst_mul,ZT.subst_ofNat]

theorem subst_update {m : ℕ} (σ : Fin n → PTm m) (w : Bool) (q b : PTm n)
    (current old base : ZT n) :
    (update w q b current old base).subst σ =
      update w (Syn.subst σ q) (Syn.subst σ b) (current.subst σ) (old.subst σ) (base.subst σ) := by
  cases w <;> simp [update]

theorem sign_zero : ZT.toZ Γ (sign (zero : PTm n)) = 1 := by
  unfold sign ZT.toZ
  rw [natEq ev_zero,natEq par_zero]
  simp

theorem sign_succ (j : PTm n) : ZT.toZ Γ (sign (succ j)) = -ZT.toZ Γ (sign j) := by
  unfold sign ZT.toZ
  rw [natEq (ev_succ _),natEq (od_succ _)]
  ring

theorem entry_zero (w : Bool) (q r b : PTm n) :
    ZT.toZ Γ (entry w q r b zero) = if w then 0 else Groth.ι (Q.mk Γ (reduced q r)) := by
  unfold entry coefficient
  rw [ZT.toZ_mul,ZT.toZ_ofNat,natEq (scaled_zero _ _ _)]
  cases w <;> simp [sign_zero]

theorem entry_vanish (w : Bool) (q r : PTm n) (late : Γ ⊢[PRAAx] lt b j) :
    ZT.toZ Γ (entry w q r b j) = 0 := by
  unfold entry
  rw [ZT.toZ_mul,ZT.toZ_ofNat,natEq (scaled_vanish _ _ late)]
  simp

theorem entry_step (w : Bool) (b : PTm n) (hq : Γ ⊢[PRAAx] le two q)
    (hj : Γ ⊢[PRAAx] lt j r) :
    ZT.toZ Γ (entry w q r (succ b) (succ j)) =
      ZT.toZ Γ (update w q b (entry w q r b (succ j)) (entry w q r b j) (entry false q r b j)) := by
  unfold update entry coefficient
  cases w <;> simp only [Bool.false_eq_true,if_false,if_true,ZT.toZ_add,ZT.toZ_mul,ZT.toZ_neg,
    ZT.toZ_sub,ZT.toZ_ofNat,sign_succ,natEq (scaled_step b hq hj),natEq (succ_eq_add_one j),
    Q.mk_zero,Q.mk_one,Q.mk_mul,Q.mk_add,map_add,map_mul,map_zero,map_one] <;> ring

def args (q r b : PTm n) := pairT q (pairT r b)

def body (w : Bool) : ZB :=
  let u := entry w (fstT (var 1)) (fstT (sndT (var 1))) (sndT (sndT (var 1))) (var 0)
  ⟨u.pos,u.neg⟩

ipra_subst args

theorem body_at (w : Bool) (q r b j : PTm n) :
    Γ ⊢[PRAAx] ZT.eq ((body w).val j (args q r b)) (entry w q r b j) := by
  change Γ ⊢[PRAAx] ZT.eq ((entry w (fstT (var 1)) (fstT (sndT (var 1)))
    (sndT (sndT (var 1))) (var 0)).subst ![j,args q r b]) _
  simp only [subst_entry,subst_fstT,subst_sndT,Syn.subst_var,Matrix.cons_val_zero,Matrix.cons_val_one]
  unfold args
  ipra_rw [fst_pair,snd_pair,fst_pair,snd_pair] using [ZT.subst_eq,subst_entry]
  exact ZT.derive rfl

#print axioms body_at
#print axioms entry_step

end LeanProofs.IPRA.Combinatorics.FrameMoments
