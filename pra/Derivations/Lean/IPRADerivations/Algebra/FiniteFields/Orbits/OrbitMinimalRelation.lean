import IPRADerivations.Algebra.FiniteFields.Orbits.OrbitMinimalWord
import IPRADerivations.Algebra.FiniteFields.FormalDerivative

/-! # The least relation as a monic polynomial

Normalize its highest nonzero digit. Minimality of the original word
still rules out a nonzero relation of any strictly smaller degree. -/

set_option autoImplicit false
set_option maxHeartbeats 650000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.WordField.Minimal

open_ipra exports
open OrbitRead (evaluateWord subst_evaluateWord eval_const eval_scale scaled)
open LeanProofs.IPRA.Algebra.FiniteFields (psmul_rem_left)

variable {n : ℕ} {Γ : List (Fm PTm n)} {p d H x u e w : PTm n}

def degree (p d H x : PTm n) := sdeg p (succ d) (first p d H x)

def lower (p d H x : PTm n) :=
  rem (nrm p (width d) (succ d) (first p d H x)) (pw p (degree p d H x))

ipra_subst degree [sdeg,subst_wdeg]
theorem subst_lower {r : ℕ} (σ : Fin n → PTm r) (p d H x : PTm n) :
    Syn.subst σ (lower p d H x) =
      lower (Syn.subst σ p) (Syn.subst σ d) (Syn.subst σ H) (Syn.subst σ x) := by
  simp only [lower,rem,pw,subst_ap2,nrm,psmul,subst_four,subst_scl,subst_width,
    subst_degree,subst_first,ConciseIPRA.PTm.subst_succ]

def relation (p d H x e w : PTm n) :=
  valid p d H ⋏ lt x (pw p d) ⋏ le one e ⋏ le e d ⋏ lt w (pw p e) ⋏
    le (pw p e) (first p d H x) ⋏ evaluateWord p d H x (fullWord p e w) ≐ zero

ipra_subst relation [subst_valid,subst_fullWord,subst_evaluateWord]

theorem floor_bound (h : Γ ⊢[PRAAx] valid p d H) (hx : Γ ⊢[PRAAx] lt x (pw p d)) :
    Γ ⊢[PRAAx] le (pw p (degree p d H x)) (first p d H x) := by
  have f := (chosen h hx).andE₁
  have top := deg_top (ne_zero_gap (pos h) f.andE₁ f.andE₂)
  ipra_cases (lt_or_le (first p d H x) (pw p (degree p d H x))) as [bad,ok] with [h,top]
  · exact .botE _ (top.impE (coef_high_zero (pos h) bad (le_refl _)))
  · exact ok

theorem eval_psmul (h : Γ ⊢[PRAAx] valid p d H) (hx : Γ ⊢[PRAAx] lt x (pw p d))
    (a u : PTm n) :
    Γ ⊢[PRAAx] evaluateWord p d H x (psmul p (width d) a u) ≐
      mul p d H (rem a p) (evaluateWord p d H x u) := by
  have ha := rem_lt a p (pos h)
  have eq : Γ ⊢[PRAAx] psmul p (width d) a u ≐ scaled p d (rem a p) u :=
    (psmul_rem_left (pos h)).eqTrans (pmul_const (pos h) ha).eqSymm
  ipra_rw [eq,eval_scale h hx ha] using [subst_evaluateWord]

theorem normalized (h : Γ ⊢[PRAAx] valid p d H) (hx : Γ ⊢[PRAAx] lt x (pw p d)) :
    Γ ⊢[PRAAx] evaluateWord p d H x (fullWord p (degree p d H x) (lower p d H x)) ≐ zero := by
  have f := (chosen h hx).andE₁
  have norm := nrm_full (base h) (prime_of_test h.andE₁) (OrbitRead.limit d) f.andE₁ f.andE₂
  have eq : Γ ⊢[PRAAx] fullWord p (degree p d H x) (lower p d H x) ≐
      psmul p (width d) (scl p (succ d) (first p d H x)) (first p d H x) := norm.eqSymm
  ipra_rw [eq,eval_psmul h hx,(chosen h hx).andE₂,right_zero h] using
    [subst_evaluateWord,subst_mul]

theorem degree_pos (h : Γ ⊢[PRAAx] valid p d H) (hx : Γ ⊢[PRAAx] lt x (pw p d)) :
    Γ ⊢[PRAAx] le one (degree p d H x) := by
  have hit := normalized h hx
  ipra_cases (zero_or_succ (degree p d H x)) as [z,s] with [h,hit]
  · have u : _ ⊢[PRAAx] fullWord p (degree p d H x) (lower p d H x) ≐ one :=
      fullWord_rem_at_zero_degree z
    ipra_rw [u,eval_const h x (base h)] at hit using [subst_evaluateWord]
    exact .botE _ ((identity h).andE₂.impE hit)
  · exact Order.zero_lt_of_eq_succ s

theorem minimal (h : Γ ⊢[PRAAx] valid p d H) (hx : Γ ⊢[PRAAx] lt x (pw p d)) :
    Γ ⊢[PRAAx] relation p d H x (degree p d H x) (lower p d H x) := by
  have f := (chosen h hx).andE₁
  have gap := ne_zero_gap (pos h) f.andE₁ f.andE₂
  exact .andI h (.andI hx (.andI (degree_pos h hx) (.andI (Order.le_of_lt_succ (deg_lt gap))
    (.andI (rem_pw_lt (pos h)) (.andI (floor_bound h hx) (normalized h hx))))))

theorem no_short (h : Γ ⊢[PRAAx] relation p d H x e w) (hu : Γ ⊢[PRAAx] lt u (pw p e))
    (hz : Γ ⊢[PRAAx] evaluateWord p d H x u ≐ zero) :
    Γ ⊢[PRAAx] u ≐ zero :=
  shorter (lt_of_lt_of_le hu h.andE₂.andE₂.andE₂.andE₂.andE₂.andE₁) hz

#print axioms minimal

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.WordField.Minimal
