import IPRADerivations.Analysis.RationalArithmetic.RationalDivision
import IPRADerivations.Core.Chain

/-! # Recovering a rational code from a sum

Cancellation at arbitrary codes recovers their normal forms.
For two well-formed inputs it recovers literal code equality. -/

set_option autoImplicit false

namespace LeanProofs.IPRA.Analysis.RationalDivision

open_ipra
open RationalArithmetic (add negative recode)
open RationalAlgebra (add_associative add_congr)
open RationalNormalForm (wellFormed normalize_fixed_point)

variable {n : ℕ} {Γ : List (Fm PTm n)} {a b c : PTm n}

theorem subtract_after_add (a b : PTm n) :
    Γ ⊢[PRAAx] subtract (add a b) b ≐ recode a :=
  ipra_chain [add_associative a b (negative b), add_congr (.eqRefl a) (subtract_self b),
    add_zero_right a]

theorem recode_of_add_eq (h : Γ ⊢[PRAAx] add a c ≐ add b c) :
    Γ ⊢[PRAAx] recode a ≐ recode b :=
  ipra_chain [← subtract_after_add a c, subtract_congr h (.eqRefl c), subtract_after_add b c]

theorem cancel_add_right (h : Γ ⊢[PRAAx] add a c ≐ add b c)
    (ha : Γ ⊢[PRAAx] wellFormed a) (hb : Γ ⊢[PRAAx] wellFormed b) :
    Γ ⊢[PRAAx] a ≐ b :=
  ipra_chain [← normalize_fixed_point a ha, recode_of_add_eq h, normalize_fixed_point b hb]

#print axioms subtract_after_add
#print axioms recode_of_add_eq
#print axioms cancel_add_right

end LeanProofs.IPRA.Analysis.RationalDivision
