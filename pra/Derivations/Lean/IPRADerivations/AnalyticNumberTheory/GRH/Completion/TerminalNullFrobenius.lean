import IPRADerivations.AnalyticNumberTheory.GRH.Arithmetic.FiniteField.FrobeniusProduct

/-! Iterated Frobenius on packed field elements. All identities apply to
the zero word and to arbitrary iteration counts. -/

set_option autoImplicit false
set_option maxHeartbeats 1320000
set_option maxRecDepth 7200

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame

open_ipra exports
open WordField (valid conjugate power plus minus subst_valid subst_conjugate subst_power
  subst_plus subst_minus)


variable {n : ℕ} {Γ : List (Fm PTm n)}
variable {p d H x y : PTm n}

theorem frob_lt (h : Γ ⊢[PRAAx] valid p d H) (x e : PTm n) :
    Γ ⊢[PRAAx] lt (conjugate p d H x e) (pw p d) :=
  WordField.power_lt h x (pw p e)

theorem frob_succ (h : Γ ⊢[PRAAx] valid p d H) (hx : Γ ⊢[PRAAx] lt x (pw p d)) (e : PTm n) :
    Γ ⊢[PRAAx] conjugate p d H x (succ e) ≐ power p d H (conjugate p d H x e) p :=
  (WordField.conjugate_next h hx e).eqTrans (WordField.conjugate_power h hx e).eqSymm

theorem frob_scalar (h : Γ ⊢[PRAAx] valid p d H) (hx : Γ ⊢[PRAAx] lt x p) (e : PTm n) :
    Γ ⊢[PRAAx] conjugate p d H x e ≐ x := by
  have small := lt_of_lt_of_le hx (le_base_pw h.andE₂.andE₁)
  ipra_induct e using [subst_conjugate]
  · exact WordField.origin h small
  ipra_step [ih] with [h,hx,small] using [subst_valid,subst_conjugate]
  ipra_rw [frob_succ h small,ih] using [subst_power]
  exact WordField.scalar_fixed h hx

theorem frob_zero (h : Γ ⊢[PRAAx] valid p d H) (e : PTm n) :
    Γ ⊢[PRAAx] conjugate p d H zero e ≐ zero :=
  frob_scalar h (WordField.pos h) e

theorem frob_one (h : Γ ⊢[PRAAx] valid p d H) (e : PTm n) :
    Γ ⊢[PRAAx] conjugate p d H one e ≐ one :=
  WordField.one_power h (pw p e)

theorem frob_add (h : Γ ⊢[PRAAx] valid p d H)
    (hx : Γ ⊢[PRAAx] lt x (pw p d)) (hy : Γ ⊢[PRAAx] lt y (pw p d)) (e : PTm n) :
    Γ ⊢[PRAAx] conjugate p d H (plus p d x y) e ≐
      plus p d (conjugate p d H x e) (conjugate p d H y e) := by
  ipra_induct e using [subst_conjugate,subst_plus]
  · ipra_rw [WordField.origin h (WordField.plus_lt h hx hy),WordField.origin h hx,
      WordField.origin h hy] using [subst_plus]
  ipra_step [ih] with [h,hx,hy] using [subst_valid,subst_conjugate,subst_plus]
  ipra_rw [frob_succ h (WordField.plus_lt h hx hy),ih,frob_succ h hx,frob_succ h hy]
    using [subst_power,subst_plus]
  exact WordField.frobenius_add h (frob_lt h _ _) (frob_lt h _ _)

theorem frob_sub (h : Γ ⊢[PRAAx] valid p d H)
    (hx : Γ ⊢[PRAAx] lt x (pw p d)) (hy : Γ ⊢[PRAAx] lt y (pw p d)) (e : PTm n) :
    Γ ⊢[PRAAx] conjugate p d H (minus p d x y) e ≐
      minus p d (conjugate p d H x e) (conjugate p d H y e) := by
  ipra_induct e using [subst_conjugate,subst_minus]
  · ipra_rw [WordField.origin h (WordField.minus_lt h hx hy),WordField.origin h hx,
      WordField.origin h hy] using [subst_minus]
  ipra_step [ih] with [h,hx,hy] using [subst_valid,subst_conjugate,subst_minus]
  ipra_rw [frob_succ h (WordField.minus_lt h hx hy),ih,frob_succ h hx,frob_succ h hy]
    using [subst_power,subst_minus]
  exact WordField.frobenius_sub h (frob_lt h _ _) (frob_lt h _ _)

theorem frob_mul (h : Γ ⊢[PRAAx] valid p d H)
    (hx : Γ ⊢[PRAAx] lt x (pw p d)) (hy : Γ ⊢[PRAAx] lt y (pw p d)) (e : PTm n) :
    Γ ⊢[PRAAx] conjugate p d H (WordField.mul p d H x y) e ≐
      WordField.mul p d H (conjugate p d H x e) (conjugate p d H y e) :=
  WordField.power_product h hx hy (pw p e)

#print axioms frob_lt
#print axioms frob_succ
#print axioms frob_scalar
#print axioms frob_zero
#print axioms frob_one
#print axioms frob_add
#print axioms frob_sub
#print axioms frob_mul

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame
