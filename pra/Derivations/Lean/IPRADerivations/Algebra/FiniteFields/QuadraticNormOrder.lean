import IPRADerivations.Algebra.FiniteFields.QuadraticNorm

/-! The norm of a primitive quadratic word has order p − 1.
Allow the constant of the defining polynomial to exceed the modulus. -/

set_option autoImplicit false
set_option maxHeartbeats 650000

namespace LeanProofs.IPRA.Algebra.FiniteFields.Quadratic

open_ipra exports
open LeanProofs.IPRA.AnalyticNumberTheory.GRH
open WordField

variable {n : ℕ} {Γ : List (Fm PTm n)} {p c g : PTm n}

theorem size_quadratic (h : Γ ⊢[PRAAx] valid p two c) :
    Γ ⊢[PRAAx] size p two ≐ succ p * size p one := by
  have deg := (pw_one_eq p).eqSymm.eqTrans (cardinality (linear h))
  have sq := (pw_succ p one).eqSymm.eqTrans (cardinality h)
  ipra_rw [pw_one_eq] at sq
  ipra_lc 𝔞(succ p) * natEq deg - natEq sq

theorem norm_order (h : Γ ⊢[PRAAx] valid p two c)
    (hg : Γ ⊢[PRAAx] generator p two c g) :
    Γ ⊢[PRAAx] order p two c (power p two c g (succ p)) ≐ size p one :=
  order_factor h hg.andE₁ (Common.one_le_succ _) (size_pos (linear h))
    (hg.andE₂.eqTrans (size_quadratic h))

theorem norm_residue (h : Γ ⊢[PRAAx] valid p two (rem c p))
    (hg : Γ ⊢[PRAAx] generator p two (rem c p) g) :
    let x := rem g p
    let y := coef p g one
    Γ ⊢[PRAAx] power p two (rem c p) g (succ p) ≐ rem (x*x + c*(y*y)) p := by
  have hp := Common.pos_of_one_le (pos h)
  exact (generator_norm h (rem_lt _ _ (pos h)) hg).eqTrans
    (AnalyticNumberTheory.GRH.rem_add_congr hp (.eqRefl _)
      (rem_mul_congr hp (rem_rem' _ hp) (.eqRefl _)))

theorem primitive_norm (h : Γ ⊢[PRAAx] valid p two (rem c p))
    (hg : Γ ⊢[PRAAx] generator p two (rem c p) g) :
    let x := rem g p
    let y := coef p g one
    let u := rem (x*x + c*(y*y)) p
    Γ ⊢[PRAAx] le one u ⋏ order p two (rem c p) u ≐ size p one := by
  have a := (power_mem h hg.andE₁ (succ p)).andE₂
  have b := norm_order h hg
  have eq := norm_residue h hg
  ipra_rw [eq] at b using [subst_order]
  exact .andI (le_congr (.eqRefl _) eq (OrderTactics.one_le_of_ne_zero a)) b

#print axioms size_quadratic
#print axioms norm_order
#print axioms norm_residue
#print axioms primitive_norm

end LeanProofs.IPRA.Algebra.FiniteFields.Quadratic
