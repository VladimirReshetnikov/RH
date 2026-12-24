import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalColumnBudget
import IPRADerivations.Core.BoundedSums

/-! # Maximum absolute numerator in the first column

Use the same entry weight as the sum bound. On integral columns
this maximum is exactly the largest absolute coefficient. -/

set_option autoImplicit false
set_option maxRecDepth 9600

namespace LeanProofs.IPRA.Analysis.RationalColumnHeight

open_ipra
open LeanProofs.IPRA.Foundations.RangeMaximum (mx subst_mx le_mx mx_le mul_mx_le)
open GaussianPolynomialDeterminantTerms (cell subst_cell)
open RationalColumnBudget (weight scalar subst_scalar)

variable {n : ℕ} {Γ : List (Fm PTm n)} {X Y d i H : PTm n}

def height (X d : PTm n) := mx weight d X

ipra_subst height [subst_mx]

theorem weight_at (X i : PTm n) :
    Γ ⊢[PRAAx] inst2 weight i X ≐ scalar (cell X i zero) := by
  ipra_eval [weight,RationalColumnBudget.coefficient]

theorem cell_le (X : PTm n) (hi : Γ ⊢[PRAAx] lt i d) :
    Γ ⊢[PRAAx] le (scalar (cell X i zero)) (height X d) :=
  le_congr (weight_at X i) (.eqRefl _) (le_mx weight hi)

theorem height_le (h : Γ ⊢[PRAAx] Fm.all (lt (var 0) (Syn.shift d) ⟶
    le (scalar (cell (Syn.shift X) (var 0) zero)) (Syn.shift H))) :
    Γ ⊢[PRAAx] le (height X d) H :=
  mx_le weight (.allImpI (le_congr (weight_at _ _).eqSymm (.eqRefl _) h.allImpOpen))

theorem mul_height_le (q : PTm n) (h : Γ ⊢[PRAAx] Fm.all (lt (var 0) (Syn.shift d) ⟶
    le (Syn.shift q * scalar (cell (Syn.shift X) (var 0) zero)) (Syn.shift H))) :
    Γ ⊢[PRAAx] le (q * height X d) H :=
  mul_mx_le weight d X q H (.allImpI (le_congr (congrMul (.eqRefl _) (weight_at _ _).eqSymm)
    (.eqRefl _) h.allImpOpen))

#print axioms weight_at
#print axioms cell_le
#print axioms height_le
#print axioms mul_height_le

end LeanProofs.IPRA.Analysis.RationalColumnHeight
