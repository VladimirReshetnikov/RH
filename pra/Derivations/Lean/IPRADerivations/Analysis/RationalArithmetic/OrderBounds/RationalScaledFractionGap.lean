import IPRADerivations.Analysis.RationalArithmetic.OrderBounds.RationalSquareMajorant
import IPRADerivations.Core.OrderTactics

/-! # Scaling the gap between two fractions

Dividing both fractions by z reduces a gap of at most 1/D to at most 1/(Dz). -/

set_option autoImplicit false

namespace LeanProofs.IPRA.Analysis.RationalScaledFractionGap

open_ipra
open GaussianEuclideanDistanceName (fraction fraction_order)
open RationalArgmin (rationalLE rationalLE_congr)
open RationalArithmetic (add)
open RationalSquareMajorant (fraction_add)

variable {n : ℕ} {Γ : List (Fm PTm n)}

theorem scaled_gap {A B C E D z : PTm n}
    (hB : Γ ⊢[PRAAx] le one B) (hE : Γ ⊢[PRAAx] le one E)
    (hD : Γ ⊢[PRAAx] le one D) (hz : Γ ⊢[PRAAx] le one z)
    (lower : Γ ⊢[PRAAx] le (B*C) (A*E))
    (upper : Γ ⊢[PRAAx] le (D*(A*E)) (D*(B*C) + B*E)) :
    Γ ⊢[PRAAx] rationalLE (fraction C (z*E)) (fraction A (z*B)) ⋏
      rationalLE (fraction A (z*B)) (add (fraction C (z*E)) (fraction one (D*z))) := by
  have zb := Common.one_le_mul _ _ hz hB
  have ze := Common.one_le_mul _ _ hz hE
  have dz := Common.one_le_mul _ _ hD hz
  refine .andI (fraction_order _ _ _ _ ze zb ?_) ?_
  · ipra_le 𝔞 z * sl lower
  · refine rationalLE_congr (.eqRefl _) (fraction_add C _ one _ ze dz).eqSymm
      (fraction_order _ _ _ _ zb (Common.one_le_mul _ _ ze dz) ?_)
    ipra_le 𝔞 z * 𝔞 z * sl upper

#print axioms scaled_gap

end LeanProofs.IPRA.Analysis.RationalScaledFractionGap
