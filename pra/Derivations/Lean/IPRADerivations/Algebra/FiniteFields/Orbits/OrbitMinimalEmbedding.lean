import IPRADerivations.Algebra.FiniteFields.Orbits.OrbitMinimalField
import IPRADerivations.Algebra.FiniteFields.FrobeniusDegree

/-! # Evaluation of powers from a minimal quotient

Read the quotient of degree e in the ambient field of degree d.
Its generator maps to the chosen element and evaluation separates
all residue words. Hence the Frobenius periods are identical. -/

set_option autoImplicit false
set_option maxHeartbeats 650000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.WordField.Minimal

open_ipra exports
open OrbitRead (evaluateWord subst_evaluateWord eval_const eval_add eval_scale
  eval_shift eval_lt raise subst_raise scaled)
open Annihilator (point subst_point point_at point_lt product_at)
open LeanProofs.IPRA.Algebra.FiniteFields (degree_dvd_of_frobenius_fix)

variable {n : ℕ} {Γ : List (Fm PTm n)} {p d H x e w u v k : PTm n}

theorem faithful (h : Γ ⊢[PRAAx] relation p d H x e w)
    (hu : Γ ⊢[PRAAx] lt u (pw p e)) (hv : Γ ⊢[PRAAx] lt v (pw p e))
    (eq : Γ ⊢[PRAAx] evaluateWord p d H x u ≐ evaluateWord p d H x v) :
    Γ ⊢[PRAAx] u ≐ v := by
  ipra_cases (eq_or_ne u v) as [same,ne] with [h,hu,hv,eq]
  · exact same
  have f := h.andE₁
  have ed := h.andE₂.andE₂.andE₂.andE₁
  have room := le_trans ed (fits d)
  have grow := pw_le_pw_exp (pos f) ed
  have nz := (minus_mem f (lt_of_lt_of_le hu grow) (lt_of_lt_of_le hv grow) ne).andE₂
  refine .botE _ (nz.impE (no_short h (padd_low (pos f) hu (pneg_low (pos f) hv room) room) ?_))
  have t := eval_add f x v (pneg p (width d) v)
  ipra_rw [padd_neg _ _ (pos f),eval_const f x (pos f)] at t using [subst_evaluateWord,subst_plus]
  exact (eval_add f _ _ _).eqTrans ((congr_plus _ _ eq (.eqRefl _)).eqTrans t.eqSymm)

theorem reduce (h : Γ ⊢[PRAAx] relation p d H x e w)
    (hu : Γ ⊢[PRAAx] lt u (pw p (succ e))) :
    Γ ⊢[PRAAx] evaluateWord p d H x (rmod p (width d) e w u) ≐ evaluateWord p d H x u := by
  ipra_obtain ⟨f,hx,_,ed,hw,_,hit⟩ := h
  have room := le_trans (Order.succ_le_succ ed) (OrbitRead.limit d)
  have hp := pos f
  have low := lt_of_lt_of_le hu (pw_le_pw_exp hp room)
  have fit := le_trans ed (fits d)
  have b := qmod_small (base f) hw fit (v := one) (le_congr (succ_eq_add_one e) (.eqRefl _) room)
    (lt_congr (.eqRefl _) (congrAp2 powF (succ_eq_add_one e) (.eqRefl _)) hu)
  have c := lt_congr (.eqRefl _) (pw_one_eq p) b
  have s := eval_scale f hx c (fullWord p e w)
  ipra_rw [hit,right_zero f] at s using [subst_mul]
  have t := eval_add f x (rmod p (width d) e w u)
    (scaled p d (qmod p (width d) e w u) (fullWord p e w))
  have split : Γ ⊢[PRAAx] plus p d (rmod p (width d) e w u)
      (scaled p d (qmod p (width d) e w u) (fullWord p e w)) ≐ u :=
    msplit (base f) hw fit u low
  ipra_rw [split,s,plus_zero f (eval_lt f _ _)] at t using [subst_evaluateWord,subst_plus]
  exact t.eqSymm

theorem by_X (f : Γ ⊢[PRAAx] valid p e w) (ed : Γ ⊢[PRAAx] le e d)
    (hu : Γ ⊢[PRAAx] lt u (pw p e)) :
    Γ ⊢[PRAAx] mul p e w u (point p e w) ≐ rmod p (width d) e w (raise p d u) := by
  have hd := f.andE₂.andE₁
  have v := full_lt_width (base f) (zero_lt_pw (pos f) one)
    (show Γ ⊢[PRAAx] lt one (e+one) by ipra_le! with [hd])
  have room : Γ ⊢[PRAAx] le (e+one+e) (width d) := by ipra_le! with [ed] using [width]
  refine (comm f _ _).eqTrans ((product_at f ed (point_lt f) hu).eqSymm.eqTrans
    (Prf.eqTrans ?_ (red_mul (base f) f.andE₂.andE₂.andE₁ (le_trans ed (fits d)) v hu room).eqSymm))
  exact rmod_congr_arg (four_congr mulProg (.eqRefl _) (.eqRefl _) (point_at f ed).eqSymm (.eqRefl _))

theorem evaluate_step (h : Γ ⊢[PRAAx] relation p d H x e w)
    (hu : Γ ⊢[PRAAx] lt u (pw p e)) :
    Γ ⊢[PRAAx] evaluateWord p d H x (mul p e w u (point p e w)) ≐
      mul p d H (evaluateWord p d H x u) x := by
  have f := h.andE₁
  have ed := h.andE₂.andE₂.andE₂.andE₁
  have room := le_trans (Order.succ_le_succ ed) (OrbitRead.limit d)
  have sm : Γ ⊢[PRAAx] lt (raise p d u) (pw p (succ e)) :=
    pmul_low_of_le_succ (pos f) (full_lt (base f) (zero_lt_pw (pos f) one)) hu (by ipra_le!) room
  ipra_rw [by_X (field h) ed hu,reduce h sm,eval_shift f x (lt_of_lt_of_le hu (pw_le_pw_exp (pos f) ed))]
    using [subst_evaluateWord]

theorem powers (h : Γ ⊢[PRAAx] relation p d H x e w) (i : PTm n) :
    Γ ⊢[PRAAx] evaluateWord p d H x (power p e w (point p e w) i) ≐ power p d H x i := by
  ipra_induct i using [subst_evaluateWord,subst_power,subst_point]
  · ipra_rw [initial,initial] using [subst_evaluateWord]
    exact eval_const h.andE₁ x (base h.andE₁)
  · ipra_step [ih] with [h] using [subst_evaluateWord,subst_power,subst_point,subst_relation]
    ipra_rw [advance,evaluate_step h (power_lt (field h) _ _),ih,advance] using [subst_evaluateWord,subst_mul]

theorem evaluate_point (h : Γ ⊢[PRAAx] relation p d H x e w) :
    Γ ⊢[PRAAx] evaluateWord p d H x (point p e w) ≐ x := by
  have t := powers h one
  ipra_rw [at_one (field h) (point_lt (field h)),at_one h.andE₁ h.andE₂.andE₁] at t using [subst_evaluateWord]
  exact t

theorem period (h : Γ ⊢[PRAAx] relation p d H x e w) :
    Γ ⊢[PRAAx] conjugate p d H x e ≐ x := by
  have fix := fixed (field h) (point_lt (field h))
  unfold conjugate at fix ⊢
  have t := powers h (pw p e)
  ipra_rw [fix,evaluate_point h] at t using [subst_evaluateWord]
  exact t.eqSymm

theorem degree_dvd (h : Γ ⊢[PRAAx] relation p d H x e w)
    (fix : Γ ⊢[PRAAx] conjugate p d H x k ≐ x) :
    Γ ⊢[PRAAx] dvd e k :=
  degree_dvd_of_frobenius_fix (field h) (faithful h (power_lt (field h) _ _) (point_lt (field h))
    ((powers h _).eqTrans (fix.eqTrans (evaluate_point h).eqSymm)))

theorem divides (h : Γ ⊢[PRAAx] relation p d H x e w) : Γ ⊢[PRAAx] dvd e d :=
  degree_dvd h (fixed h.andE₁ h.andE₂.andE₁)

#print axioms period
#print axioms degree_dvd
#print axioms divides

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.WordField.Minimal
