import IPRADerivations.AnalyticNumberTheory.GRH.Arithmetic.FiniteField.MonicFactor

/-! Multiply successive monic linear factors X−u^(p^i).
The empty word represents the degree-zero polynomial one. -/

set_option autoImplicit false
set_option maxHeartbeats 650000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.WordField.Monic

open_ipra exports
open LeanProofs.IPRA.Foundations.ConstantRadixPacking (packed subst_packed packed_lt packed_digit)
open LeanProofs.ConciseIPRA.PTm (app)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def opposite (p d u : PTm n) := minus p d zero u
ipra_subst opposite [subst_minus]

private def push : PTm 6 :=
  adjoin (var 2) (var 3) (var 4)
    (opposite (var 2) (var 3) (conjugate (var 2) (var 3) (var 4) (var 5) (var 0)))
    (var 0) (var 1)

def orbit (p d H u k : PTm n) :=
  app (recDef (zero : PTm 4) push) (Fin.cases k (four p d H u))

theorem subst_orbit {r : ℕ} (σ : Fin n → PTm r) (p d H u k : PTm n) :
    Syn.subst σ (orbit p d H u k) =
      orbit (Syn.subst σ p) (Syn.subst σ d) (Syn.subst σ H) (Syn.subst σ u) (Syn.subst σ k) := by
  simp only [orbit,four,three,subst_counter_app,subst_counter_args]

theorem start (p d H u : PTm n) : Γ ⊢[PRAAx] orbit p d H u zero ≐ zero := by
  simpa [orbit] using rec_zero (Γ := Γ) (zero : PTm 4) push (four p d H u)

theorem push_factor (p d H u k : PTm n) :
    Γ ⊢[PRAAx] orbit p d H u (succ k) ≐
      adjoin p d H (opposite p d (conjugate p d H u k)) k (orbit p d H u k) := by
  have r := rec_succ (Γ := Γ) (zero : PTm 4) push k (four p d H u)
  simp only [push,subst_adjoin,subst_opposite,subst_conjugate,Syn.subst_var] at r
  exact r

variable {p d H u : PTm n}

theorem opposite_lt (h : Γ ⊢[PRAAx] valid p d H) (hu : Γ ⊢[PRAAx] lt u (pw p d)) :
    Γ ⊢[PRAAx] lt (opposite p d u) (pw p d) :=
  minus_lt h (zero_lt_pw (pos h) d) hu

theorem orbit_small (h : Γ ⊢[PRAAx] valid p d H) (u k : PTm n) :
    Γ ⊢[PRAAx] small p d k (orbit p d H u k) := by
  ipra_cases (zero_or_succ k) as [z,s] with [h]
  · unfold small
    ipra_rw [z,start,pw_zero] using [subst_orbit]
    exact le_refl _
  · ipra_rw [s,push_factor] using [subst_orbit,subst_small]
    exact adjoin_small h _ _ _

#print axioms push_factor
#print axioms orbit_small

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.WordField.Monic
