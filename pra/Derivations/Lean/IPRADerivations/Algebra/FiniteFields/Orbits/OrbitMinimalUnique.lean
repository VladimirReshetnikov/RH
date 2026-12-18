import IPRADerivations.Algebra.FiniteFields.Orbits.OrbitMinimalEmbedding
import IPRADerivations.Algebra.PolynomialWords.MonicAddition

/-! # Uniqueness and linear minimal polynomials

Separate the leading monomial, then compare the two lower words by
faithful evaluation. A unit cannot have polynomial X, and 1 has X−1. -/

set_option autoImplicit false
set_option maxHeartbeats 650000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.WordField.Minimal

open_ipra exports
open OrbitRead (evaluateWord subst_evaluateWord eval_monomial eval_add eval_const eval_lt)

variable {n : ℕ} {Γ : List (Fm PTm n)} {p d H x e w v : PTm n}

theorem eval_full (f : Γ ⊢[PRAAx] valid p d H) (hx : Γ ⊢[PRAAx] lt x (pw p d))
    (ed : Γ ⊢[PRAAx] le e d) (hw : Γ ⊢[PRAAx] lt w (pw p e)) :
    Γ ⊢[PRAAx] evaluateWord p d H x (fullWord p e w) ≐
      plus p d (evaluateWord p d H x w) (power p d H x e) := by
  have sum : Γ ⊢[PRAAx] plus p d w (xw p e) ≐ fullWord p e w :=
    padd_monic (base f) hw (lt_of_le_of_lt ed (OrbitRead.limit d))
  ipra_rw [sum.eqSymm,eval_add f,eval_monomial f hx ed] using [subst_evaluateWord,subst_plus]

theorem unique (h : Γ ⊢[PRAAx] relation p d H x e w)
    (hv : Γ ⊢[PRAAx] lt v (pw p e)) (hit : Γ ⊢[PRAAx] evaluateWord p d H x (fullWord p e v) ≐ zero) :
    Γ ⊢[PRAAx] w ≐ v := by
  ipra_obtain ⟨f,hx,_,ed,hw,_,hz⟩ := h
  have a := (eval_full f hx ed hw).eqSymm.eqTrans hz
  have b := (eval_full f hx ed hv).eqSymm.eqTrans hit
  exact faithful h hw hv (cancel_plus f (eval_lt f _ _) (eval_lt f _ _) (a.eqTrans b.eqSymm))

theorem unit (h : Γ ⊢[PRAAx] relation p d H x e w) (nz : Γ ⊢[PRAAx] neg (x ≐ zero)) :
    Γ ⊢[PRAAx] neg (e ≐ one ⋏ w ≐ zero) := by
  ipra_obtain ⟨f,hx,_,_,_,_,hz⟩ := h
  have t := (eval_monomial f hx f.andE₂.andE₁).eqTrans (at_one f hx)
  ipra_enter [he] with [nz,hz,t]
  ipra_rw [he.andE₁,he.andE₂] at hz using [subst_fullWord,subst_evaluateWord]
  exact nz.impE (t.eqSymm.eqTrans hz)

theorem at_identity (h : Γ ⊢[PRAAx] relation p d H one e w) :
    Γ ⊢[PRAAx] e ≐ one ⋏ w ≐ monus p one := by
  have f := h.andE₁
  have hp := pos f
  have he := h.andE₂.andE₂.andE₁
  have a := Common.pos_of_one_le he
  have div := degree_dvd h (Annihilator.iterate_const f (base f) one)
  have de := le_antisymm (le_congr a.eqSymm (.eqRefl _)
    (dvd_le (dvd_congr_left a div) (Common.pos_of_one_le (le_refl one)))) he
  ipra_rw [de] at h using [subst_relation]
  refine .andI de (unique h (lt_congr (.eqRefl _) (pw_one_eq p).eqSymm (pred_word_lt hp)) ?_)
  have lo := pred_word_lt hp
  refine (eval_full f (identity f).andE₁ f.andE₂.andE₁
    (lt_congr (.eqRefl _) (pw_one_eq p).eqSymm lo)).eqTrans ?_
  ipra_rw [eval_const f one lo,at_one f (identity f).andE₁] using [subst_plus]
  exact (padd_low_word hp lo (base f) (le_trans f.andE₂.andE₁ (fits d))).eqTrans (rem_pred_add_one hp)

#print axioms unique
#print axioms at_identity

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.WordField.Minimal
