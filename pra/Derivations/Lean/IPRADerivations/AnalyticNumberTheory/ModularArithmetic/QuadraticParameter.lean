import IPRADerivations.Core.Conjunction
import IPRADerivations.Core.Header
import IPRADerivations.Core.OrderTactics

/-! # A quadratic parameter along an arithmetic progression

If the modulus is 4u and the remainder is 4v − 1, the parameter
c = (d + 1)/4 can be read directly from the quotient. -/

set_option autoImplicit false

namespace LeanProofs.IPRA.AnalyticNumberTheory.QuadraticParameter

open_ipra

variable {n : ℕ} {Γ : List (Fm PTm n)} {d M r u v : PTm n}

theorem progression (res : Γ ⊢[PRAAx] rem d M ≐ r) (modulus : Γ ⊢[PRAAx] M ≐ two*two*u)
    (offset : Γ ⊢[PRAAx] r+one ≐ two*two*v) :
    Γ ⊢[PRAAx] d+one ≐ two*two*(u*quo d M+v) ⋏ le one (u*quo d M+v) ⋏
      le (u*quo d M+v) d ⋏ le r d := by
  have split := (div_mod_eq d M).eqTrans (congrAdd (.eqRefl _) res)
  have disc : Γ ⊢[PRAAx] d+one ≐ two*two*(u*quo d M+v) := by
    ipra_lc natEq split + 𝔞 (quo d M)*natEq modulus + natEq offset
  have pos := OrderTactics.one_le_of_mul_right (le_congr (.eqRefl _) disc (le_add_left one d))
  refine ipra_and [disc,pos,?_,le_congr (.eqRefl _) split.eqSymm (le_add_left r _)]
  ipra_le 3 * sl pos + 2 with natEq disc

#print axioms progression

end LeanProofs.IPRA.AnalyticNumberTheory.QuadraticParameter
