import IPRADerivations.AnalyticNumberTheory.GRH.Arithmetic.FiniteField.OrbitUnique
import IPRADerivations.AnalyticNumberTheory.GRH.Arithmetic.FiniteField.AnnihilatorFrobenius

/-! Evaluating a prime-field polynomial commutes with every
iterate of Frobenius. All rotations of a root exponent therefore
satisfy the same relation. -/

set_option autoImplicit false
set_option maxHeartbeats 630000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.WordField.OrbitRead

open_ipra exports

variable {n : ℕ} {Γ : List (Fm PTm n)}

variable {p d H g w a b x : PTm n}

theorem horner_conjugate (h : Γ ⊢[PRAAx] valid p d H)
    (hx : Γ ⊢[PRAAx] lt x (pw p d)) (w j k : PTm n) :
    Γ ⊢[PRAAx] conjugate p d H (horner p d H w x k) j ≐
      horner p d H w (conjugate p d H x j) k := by
  ipra_induct k using [subst_horner,subst_conjugate]
  · ipra_rw [leading,leading] using [subst_conjugate]
    exact Annihilator.iterate_const h (base h) _
  · ipra_step [ih] with [h,hx] using [subst_valid,subst_horner,subst_conjugate]
    ipra_rw [coefficient,coefficient] using [subst_conjugate]
    have hp := pos h
    have t := coef_lt (Syn.shift p) (Syn.shift w) (monus (Syn.shift d) (succ (var 0))) hp
    refine (Annihilator.iterate_add h (bound h _ _) (lt_of_lt_of_le t (le_base_pw h.andE₂.andE₁)) _).eqTrans ?_
    refine congr_plus _ _ ?_ (Annihilator.iterate_const h t _)
    unfold conjugate at ih ⊢
    refine (power_product h (horner_lt h _ _ _) hx _).eqTrans ?_
    ipra_rw [ih] using [subst_mul]

theorem rotated (h : Γ ⊢[PRAAx] valid p d H) (hg : Γ ⊢[PRAAx] generator p d H g)
    (z : Γ ⊢[PRAAx] atPower p d H g w a ≐ zero) (j : PTm n)
    (e : Γ ⊢[PRAAx] rem (a*pw p j) (size p d) ≐ b) :
    Γ ⊢[PRAAx] atPower p d H g w b ≐ zero := by
  have t := horner_conjugate h (power_lt h g a) w j d
  unfold atPower at z ⊢
  ipra_rw [z,Annihilator.iterate_const h (pos h),frobenius h hg.andE₁,e] at t
    using [subst_horner,subst_conjugate,subst_power]
  exact t.eqSymm

#print axioms horner_conjugate
#print axioms rotated

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.WordField.OrbitRead
