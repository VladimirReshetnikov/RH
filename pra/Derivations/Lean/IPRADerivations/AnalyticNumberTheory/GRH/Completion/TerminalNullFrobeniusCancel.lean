import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullFrobeniusRoot

/-! Moving Frobenius through a paired direction. A zero at the conjugate
argument already vanishes at the original word, and the inverse map
obeys the same cancellation law. -/

set_option autoImplicit false
set_option maxHeartbeats 1320000
set_option maxRecDepth 7200

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame

open_ipra exports
open WordField (valid conjugate power plus minus subst_valid subst_conjugate subst_power
  subst_plus subst_minus)


variable {n : ℕ} {Γ : List (Fm PTm n)}
variable {p d H x y : PTm n}

theorem frob_injective (h : Γ ⊢[PRAAx] valid p d H)
    (hx : Γ ⊢[PRAAx] lt x (pw p d)) (hy : Γ ⊢[PRAAx] lt y (pw p d)) (e : PTm n)
    (same : Γ ⊢[PRAAx] conjugate p d H x e ≐ conjugate p d H y e) :
    Γ ⊢[PRAAx] x ≐ y := by
  refine (root_frob h hx e).eqSymm.eqTrans ?_
  ipra_rw [same] using [subst_frobRoot]
  exact root_frob h hy e

theorem frob_zero_of (h : Γ ⊢[PRAAx] valid p d H)
    (hx : Γ ⊢[PRAAx] lt x (pw p d)) (e : PTm n)
    (off : Γ ⊢[PRAAx] conjugate p d H x e ≐ zero) :
    Γ ⊢[PRAAx] x ≐ zero :=
  frob_injective h hx (le_trans Common.one_le_two (WordField.identity h).andE₁) e
    (off.eqTrans (frob_zero h e).eqSymm)

theorem root_injective (h : Γ ⊢[PRAAx] valid p d H)
    (hx : Γ ⊢[PRAAx] lt x (pw p d)) (hy : Γ ⊢[PRAAx] lt y (pw p d)) (e : PTm n)
    (same : Γ ⊢[PRAAx] frobRoot p d H x e ≐ frobRoot p d H y e) :
    Γ ⊢[PRAAx] x ≐ y :=
  frob_injective h hx hy (monus d (rem e d)) same

theorem root_zero (h : Γ ⊢[PRAAx] valid p d H) (e : PTm n) :
    Γ ⊢[PRAAx] frobRoot p d H zero e ≐ zero :=
  frob_zero h _

theorem root_zero_of (h : Γ ⊢[PRAAx] valid p d H)
    (hx : Γ ⊢[PRAAx] lt x (pw p d)) (e : PTm n)
    (off : Γ ⊢[PRAAx] frobRoot p d H x e ≐ zero) :
    Γ ⊢[PRAAx] x ≐ zero :=
  frob_zero_of h hx (monus d (rem e d)) off

theorem frob_mul_root (h : Γ ⊢[PRAAx] valid p d H)
    (hx : Γ ⊢[PRAAx] lt x (pw p d)) (hy : Γ ⊢[PRAAx] lt y (pw p d)) (e : PTm n) :
    Γ ⊢[PRAAx] conjugate p d H (WordField.mul p d H x (frobRoot p d H y e)) e ≐
      WordField.mul p d H (conjugate p d H x e) y := by
  ipra_rw [frob_mul h hx (frob_root_lt h y e),frob_root h hy] using [WordField.subst_mul]

theorem root_mul_frob (h : Γ ⊢[PRAAx] valid p d H)
    (hx : Γ ⊢[PRAAx] lt x (pw p d)) (hy : Γ ⊢[PRAAx] lt y (pw p d)) (e : PTm n) :
    Γ ⊢[PRAAx] frobRoot p d H (WordField.mul p d H (conjugate p d H x e) y) e ≐
      WordField.mul p d H x (frobRoot p d H y e) := by
  ipra_rw [← frob_mul_root h hx hy e] using [subst_frobRoot]
  exact root_frob h (WordField.bound h _ _) e

#print axioms frob_injective
#print axioms frob_zero_of
#print axioms root_injective
#print axioms root_zero
#print axioms root_zero_of
#print axioms frob_mul_root
#print axioms root_mul_frob

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame
