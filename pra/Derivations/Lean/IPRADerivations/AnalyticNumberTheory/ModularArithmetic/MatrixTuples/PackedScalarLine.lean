import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.MatrixTuples.FrameLineCounts
import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.MatrixTuples.PackedScalarEntry
import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.NonzeroResidue
import IPRADerivations.Core.Chain

/-! # Scalar shifts on a line in the kernel

On any column killed by A the shifted matrix A + aI acts by the
one-dimensional scalar a. At a prime every nonzero residue gives
an explicit inverse for this action. -/

set_option autoImplicit false
set_option maxHeartbeats 530000

namespace LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic.PackedRectangle

open_ipra exports
open LeanProofs.IPRA.AnalyticNumberTheory.Primes (prime)
open LeanProofs.IPRA.Foundations.FiniteSetExponential (rem_of_lt)

variable {n : ℕ} {Γ : List (Fm PTm n)} {p m t a A V : PTm n}

theorem scalar_line_entry (hp : Γ ⊢[PRAAx] le two p) (ha : Γ ⊢[PRAAx] lt a p) :
    Γ ⊢[PRAAx] entry p one (scalarMatrix p one a) zero zero ≐ a := by
  have u := le_trans Common.one_le_two hp
  have e := mul_scalarMatrix_at a hp (unit_lt one u) (le_refl one) (le_refl one)
  ipra_rw [unit_mul hp (scalarMatrix_lt one a u)] at e using [subst_entry]
  have d := (unit_at hp (le_refl one) (le_refl one)).eqTrans (eqb_of_eq (.eqRefl zero))
  exact ipra_chain [e,congrAp2 remF ((congrMul d (.eqRefl a)).eqTrans (IPRA.one_mul a)) (.eqRefl p),
    rem_of_lt (Common.pos_of_two_le hp) ha]

theorem scalar_line_unit (hp : Γ ⊢[PRAAx] prime p) (ha : Γ ⊢[PRAAx] lt a p)
    (pos : Γ ⊢[PRAAx] le one a) :
    Γ ⊢[PRAAx] mul p one one one (scalarMatrix p one a)
      (scalarMatrix p one (PowerResidue.res a p one)) ≐ unit p one := by
  have u := le_trans Common.one_le_two hp.andE₁
  refine unit_one_of_entry hp.andE₁ (mul_lt _ _ _ _ _ u) ?_
  exact ipra_chain [mul_scalarMatrix_at _ hp.andE₁ (scalarMatrix_lt one a u) (le_refl one) (le_refl one),
    congrAp2 remF (congrMul (scalar_line_entry hp.andE₁ ha) (.eqRefl _)) (.eqRefl p),
    prime_inverse_of_lt hp pos ha]

/-- First multiply by the identity to obtain a bounded representative of V. -/
theorem scalarMatrix_slide_any (a : PTm n) (hp : Γ ⊢[PRAAx] le two p) :
    Γ ⊢[PRAAx] mul p m m t (scalarMatrix p m a) V ≐ mul p m t t V (scalarMatrix p t a) := by
  have u := le_trans Common.one_le_two hp
  exact ipra_chain [mul_eq p m m t (mul_unit hp (scalarMatrix_lt m a u)).eqSymm (.eqRefl V),
    mul_assoc m m m t _ _ _ u,scalarMatrix_slide a hp (mul_lt m m t (unit p m) V u),
    mul_assoc m m t t _ _ _ u,unit_mul hp (mul_lt m t t V (scalarMatrix p t a) u)]

theorem scalar_line_action (hp : Γ ⊢[PRAAx] le two p)
    (kill : Γ ⊢[PRAAx] mul p m m one A V ≐ zero) :
    Γ ⊢[PRAAx] mul p m m one (add p m m A (scalarMatrix p m a)) V ≐
      mul p m one one V (scalarMatrix p one a) := by
  have u := le_trans Common.one_le_two hp
  exact ipra_chain [add_mul _ _ _ _ _ _ u,add_eq p m one kill (scalarMatrix_slide_any a hp),
    add_comm _ _ _ _ u,add_zero u (mul_lt m one one V (scalarMatrix p one a) u)]

theorem scalar_shift_zero (hp : Γ ⊢[PRAAx] le two p) (ha : Γ ⊢[PRAAx] lt A (size p m m)) :
    Γ ⊢[PRAAx] add p m m A (scalarMatrix p m zero) ≐ A :=
  (add_eq p m m (.eqRefl A) (scalarMatrix_zero p m)).eqTrans (add_zero (le_trans Common.one_le_two hp) ha)

#print axioms scalar_line_entry
#print axioms scalar_line_unit
#print axioms scalarMatrix_slide_any
#print axioms scalar_line_action
#print axioms scalar_shift_zero

end LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic.PackedRectangle
