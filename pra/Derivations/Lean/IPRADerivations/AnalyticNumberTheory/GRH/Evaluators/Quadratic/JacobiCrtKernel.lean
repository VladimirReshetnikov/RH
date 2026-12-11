import IPRADerivations.AnalyticNumberTheory.GRH.Characters.Arithmetic.CrtResidueDecode
import IPRADerivations.AnalyticNumberTheory.GRH.Evaluators.Quadratic.JacobiCharacter
import IPRADerivations.Core.OrderTactics

/-!
# The Jacobi convolution kernel in CRT coordinates

The value at the sum of two CRT representatives factors as the two local
characters at the sums of their respective coordinates. This is the
entrywise identity for composition of the two character transforms.
-/

set_option autoImplicit false

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.JacobiCrtKernel

open_ipra
open CrtResidueDecode (decode decode_coordinates)
open JacobiCharacter (positive negative congr_argument denominator_product)

variable {n : ℕ} {Γ : List (Fm PTm n)}

/-- Both sign parts of the convolution kernel factor through the two CRT coordinates. -/
theorem kernel_crt (m N a b u v : PTm n) (hm : Γ ⊢[PRAAx] m ≐ succ (pred m))
    (hN : Γ ⊢[PRAAx] le two N) (coprime : Γ ⊢[PRAAx] gcd m N ≐ one)
    (ha : Γ ⊢[PRAAx] lt a m) (hb : Γ ⊢[PRAAx] lt b N)
    (hu : Γ ⊢[PRAAx] lt u m) (hv : Γ ⊢[PRAAx] lt v N) :
    let point := decode m N u v + decode m N a b
    Γ ⊢[PRAAx] (positive (m*N) point ≐ positive m (u+a)*positive N (v+b)+negative m (u+a)*negative N (v+b)) ⋏
      (negative (m*N) point ≐ positive m (u+a)*negative N (v+b)+negative m (u+a)*positive N (v+b)) := by
  intro point
  have posN : Γ ⊢[PRAAx] N ≐ succ (pred N) := by ipra_pos [hN]
  have first := decode_coordinates m N a b hm hN coprime ha hb
  have second := decode_coordinates m N u v hm hN coprime hu hv
  have redM := rem_add_congr hm
    (second.andE₂.andE₁.eqTrans (Division.div_mod_of_lt hm hu).andE₂.eqSymm)
    (first.andE₂.andE₁.eqTrans (Division.div_mod_of_lt hm ha).andE₂.eqSymm)
  have redN := rem_add_congr posN
    (second.andE₂.andE₂.eqTrans (Division.div_mod_of_lt posN hv).andE₂.eqSymm)
    (first.andE₂.andE₂.eqTrans (Division.div_mod_of_lt posN hb).andE₂.eqSymm)
  have atM := congr_argument hm redM
  have atN := congr_argument posN redN
  have composite := denominator_product m N point hm posN
  exact .andI (composite.andE₁.eqTrans
      (congrAdd (congrMul atM.andE₁ atN.andE₁) (congrMul atM.andE₂ atN.andE₂)))
    (composite.andE₂.eqTrans
      (congrAdd (congrMul atM.andE₁ atN.andE₂) (congrMul atM.andE₂ atN.andE₁)))

#print axioms kernel_crt

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.JacobiCrtKernel
