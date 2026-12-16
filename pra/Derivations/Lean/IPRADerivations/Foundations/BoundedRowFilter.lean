import IPRADerivations.Foundations.BoundedRetention
import IPRADerivations.Foundations.PackedRowTerms

/-! # Refine a row filter by an independently computed bounded test -/

set_option autoImplicit false

namespace LeanProofs.IPRA.Foundations.BoundedSyntax

open_ipra

variable {n : ℕ} {Γ : List (Fm PTm n)} {K : PTm 2} {A : BFm 2} {i N x : PTm n}

/-- A rejected row remains rejected. A passing test leaves the old value intact. -/
def refineRows (K : PTm 2) (A : BFm 2) : PTm 2 := K * bit A var

theorem refineRows_at (K : PTm 2) (A : BFm 2) (i x : PTm n) :
    inst2 (refineRows K A) i x = inst2 K i x * bit A ![i,x] := by
  simp only [inst2,refineRows,PTm.subst_mul,bit_subst,Syn.subst_var]

theorem refineRows_iff (K : PTm 2) (A : BFm 2) (i x : PTm n) :
    Γ ⊢[PRAAx] Fm.iff (neg (inst2 (refineRows K A) i x ≐ zero))
      (neg (inst2 K i x ≐ zero) ⋏ (formula A).subst ![i,x]) := by
  rw [refineRows_at]
  refine .iffI (.impI (.andI (.impI ?_) ((bit_nonzero_iff A _).iffMp (.impI ?_)))) (.impI ?_)
  · exact .impE Prf.hyp1 (mul_eq_zero_of_left .hyp0)
  · exact .impE Prf.hyp1 (mul_eq_zero_of_right .hyp0)
  have pass := (bounded_reflection (Γ := (neg (inst2 K i x ≐ zero) ⋏
    (formula A).subst ![i,x]) :: Γ) A ![i,x]).iffMpr Prf.hyp0.andE₂
  exact .impI (.impE Prf.hyp1.andE₁
    (((congrMul (.eqRefl (inst2 K i x)) pass.wk).eqTrans ((mul_comm _ _).eqTrans (one_mul _))).eqSymm.eqTrans .hyp0))

theorem onRows_refine (K : PTm 2) (A : BFm 2) (N x : PTm n) :
    Γ ⊢[PRAAx] onRows (refineRows K A) N x ((formula A).subst ![var 0,Syn.shift x]) :=
  .allI (.impI (.impI ((refineRows_iff K A _ _).iffMp .hyp0).andE₂))

theorem onRows_refine_here {Δ : List (Fm PTm 1)} (K : PTm 2) (A : BFm 2) (N : PTm 1) :
    Δ ⊢[PRAAx] onRows (refineRows K A) N (var 0) (formula A) := by
  have sub : (![var 0,Syn.shift (var 0 : PTm 1)] : Fin 2 → PTm 2) = var := by
    funext j
    fin_cases j <;> rfl
  have h := onRows_refine (Γ := Δ) K A N (var 0)
  rwa [sub,Fm.subst_id] at h

#print axioms onRows_refine_here
#print axioms refineRows_iff
#print axioms onRows_refine

end LeanProofs.IPRA.Foundations.BoundedSyntax
