import IPRADerivations.AnalyticNumberTheory.GRH.Arithmetic.FiniteField.OrbitReduction
import IPRADerivations.AnalyticNumberTheory.GRH.Arithmetic.FiniteField.OrbitShift
import IPRADerivations.AnalyticNumberTheory.GRH.Arithmetic.FiniteField.AnnihilatorPoint

/-! The modulus w need not yet be irreducible. At any root x
in the known field the powers of the class of X modulo w
evaluate to the corresponding powers of x. -/

set_option autoImplicit false
set_option maxHeartbeats 630000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.WordField.OrbitRead

open_ipra exports
open Annihilator (point subst_point ring act_comm pow_bound)

variable {n : ℕ} {Γ : List (Fm PTm n)}

variable {p d H x u v w k L : PTm n}

def residue (p d w i : PTm n) := power p d w (point p d w) i
ipra_subst residue [subst_power,subst_point]

theorem quotient (h : Γ ⊢[PRAAx] valid p d H) (hw : Γ ⊢[PRAAx] lt w (pw p d)) :
    Γ ⊢[PRAAx] ring p d w :=
  .andI (base h) (.andI h.andE₂.andE₁ hw)

theorem root_lt (h : Γ ⊢[PRAAx] valid p d H) (hw : Γ ⊢[PRAAx] lt w (pw p d)) :
    Γ ⊢[PRAAx] lt (point p d w) (pw p d) :=
  rmod_lt (base h) hw (fits d) _ (full_lt_width (base h) (zero_lt_pw (pos h) _)
    (lt_of_le_of_lt h.andE₂.andE₁ (limit d)))

theorem raise_lt (h : Γ ⊢[PRAAx] valid p d H) (hu : Γ ⊢[PRAAx] lt u (pw p d)) :
    Γ ⊢[PRAAx] lt (raise p d u) (pw p (succ d)) :=
  pmul_low_of_le_succ (pos h) (full_lt (base h) (zero_lt_pw (pos h) one)) hu
    (by ipra_le!) (limit d)

theorem by_X (h : Γ ⊢[PRAAx] valid p d H) (hw : Γ ⊢[PRAAx] lt w (pw p d))
    (hu : Γ ⊢[PRAAx] lt u (pw p d)) :
    Γ ⊢[PRAAx] mul p d w u (point p d w) ≐ rmod p (width d) d w (raise p d u) := by
  have hd := h.andE₂.andE₁
  have v := full_lt_width (base h) (zero_lt_pw (pos h) one)
    (show Γ ⊢[PRAAx] lt one (d+one) by ipra_le! with [hd])
  exact (act_comm (quotient h hw) _ _).eqTrans
    (red_mul (base h) hw (fits d) v hu (by ipra_le! using [width])).eqSymm

theorem powers (h : Γ ⊢[PRAAx] valid p d H) (hx : Γ ⊢[PRAAx] lt x (pw p d))
    (hw : Γ ⊢[PRAAx] lt w (pw p d)) (root : Γ ⊢[PRAAx] horner p d H w x d ≐ zero)
    (i : PTm n) :
    Γ ⊢[PRAAx] read p d H x (residue p d w i) ≐ power p d H x i := by
  unfold residue
  ipra_induct i using [subst_read,subst_power,subst_point]
  · ipra_rw [initial,initial] using [subst_read]
    exact read_const h x (base h)
  · ipra_step [ih] with [h,hx,hw,root] using
      [subst_read,subst_power,subst_point,subst_valid,subst_horner]
    have v := pow_bound (quotient h hw) (point (Syn.shift p) (Syn.shift d) (Syn.shift w)) (var 0)
    ipra_rw [advance,by_X h hw v] using [subst_read,subst_mul]
    refine (reduce h hx hw root (raise_lt h v)).eqTrans ((shift h _ _).eqTrans ?_)
    ipra_rw [ih,advance] using [subst_mul]

#print axioms by_X
#print axioms powers

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.WordField.OrbitRead
