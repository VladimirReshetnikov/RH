import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullFrobenius

/-! The degree d is a period of Frobenius at every canonical word. To
invert the e-th iterate, advance by d minus the residue of e modulo d.
The inverse thus needs at most d iterations even when e is large. -/

set_option autoImplicit false
set_option maxHeartbeats 1320000
set_option maxRecDepth 7200

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame

open_ipra exports
open WordField (valid conjugate power plus minus subst_valid subst_conjugate subst_power
  subst_plus subst_minus)


variable {n : ℕ} {Γ : List (Fm PTm n)}
variable {p d H x y : PTm n}

theorem frob_comp (h : Γ ⊢[PRAAx] valid p d H) (hx : Γ ⊢[PRAAx] lt x (pw p d)) (i j : PTm n) :
    Γ ⊢[PRAAx] conjugate p d H (conjugate p d H x i) j ≐ conjugate p d H x (i+j) := by
  unfold conjugate
  ipra_rw [pw_add,WordField.power_mul h hx] using [subst_power]

theorem frob_comm (h : Γ ⊢[PRAAx] valid p d H) (hx : Γ ⊢[PRAAx] lt x (pw p d)) (i j : PTm n) :
    Γ ⊢[PRAAx] conjugate p d H (conjugate p d H x i) j ≐
      conjugate p d H (conjugate p d H x j) i := by
  ipra_rw [frob_comp h hx,frob_comp h hx,add_comm i j] using [subst_conjugate]

theorem frob_period (h : Γ ⊢[PRAAx] valid p d H) (hx : Γ ⊢[PRAAx] lt x (pw p d)) (k : PTm n) :
    Γ ⊢[PRAAx] conjugate p d H x (d*k) ≐ x := by
  ipra_induct k using [subst_conjugate]
  · ipra_rw [mul_zero] using [subst_conjugate]
    exact WordField.origin h hx
  ipra_step [ih] with [h,hx] using [subst_valid,subst_conjugate]
  ipra_rw [mul_succ,← frob_comp h hx,ih] using [subst_conjugate]
  exact WordField.fixed h hx

theorem frob_rem (h : Γ ⊢[PRAAx] valid p d H) (hx : Γ ⊢[PRAAx] lt x (pw p d)) (e : PTm n) :
    Γ ⊢[PRAAx] conjugate p d H x e ≐ conjugate p d H x (rem e d) := by
  have u := (div_mod_at (x := e) (Common.pos_of_one_le h.andE₂.andE₁)).andE₁
  have fold := frob_comp h hx (d*quo e d) (rem e d)
  ipra_rw [u.eqSymm,frob_period h hx] at fold using [subst_conjugate]
  exact fold.eqSymm

def frobRoot (p d H x e : PTm n) := conjugate p d H x (monus d (rem e d))

ipra_subst frobRoot [subst_conjugate]

theorem frob_root_lt (h : Γ ⊢[PRAAx] valid p d H) (x e : PTm n) :
    Γ ⊢[PRAAx] lt (frobRoot p d H x e) (pw p d) :=
  frob_lt h x _

theorem frob_root (h : Γ ⊢[PRAAx] valid p d H) (hx : Γ ⊢[PRAAx] lt x (pw p d)) (e : PTm n) :
    Γ ⊢[PRAAx] conjugate p d H (frobRoot p d H x e) e ≐ x := by
  have r := (div_mod_at (x := e) (Common.pos_of_one_le h.andE₂.andE₁)).andE₂
  have split := (eq_add_of_le (le_of_lt r)).eqTrans (add_comm _ _)
  refine (frob_rem h (frob_root_lt h x e) e).eqTrans ?_
  unfold frobRoot
  ipra_rw [frob_comp h hx,split.eqSymm] using [subst_conjugate]
  exact WordField.fixed h hx

theorem root_frob (h : Γ ⊢[PRAAx] valid p d H) (hx : Γ ⊢[PRAAx] lt x (pw p d)) (e : PTm n) :
    Γ ⊢[PRAAx] frobRoot p d H (conjugate p d H x e) e ≐ x :=
  (frob_comm h hx e (monus d (rem e d))).eqTrans (frob_root h hx e)

#print axioms frob_comp
#print axioms frob_comm
#print axioms frob_period
#print axioms frob_rem
#print axioms frob_root_lt
#print axioms frob_root
#print axioms root_frob

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame
