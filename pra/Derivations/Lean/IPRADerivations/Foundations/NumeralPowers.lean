import IPRADerivations.Core.CommonLemmas

/-! # Raising a fixed numeral power to a variable exponent -/

set_option autoImplicit false

namespace LeanProofs.IPRA

open_ipra

variable {n : ℕ} {Γ : List (Fm PTm n)}

/-- Rewrite a base such as 8 as a power of 2 and scale the exponent. -/
theorem pw_pow_numeral (a b : ℕ) (e : PTm n) :
    Γ ⊢[PRAAx] pw (num (a ^ b)) e ≐ pw (num a) (num b * e) :=
  (congrAp2 powF (.eqRefl e) (pw_numeral a b).eqSymm).eqTrans (pw_pow (num a) (num b) e)

theorem pw_square_numeral (a : ℕ) (e : PTm n) :
    Γ ⊢[PRAAx] pw (num (a ^ 2)) e ≐ pw (num a) e * pw (num a) e :=
  (pw_pow_numeral a 2 e).eqTrans (Common.pw_double (num a) e)

end LeanProofs.IPRA
