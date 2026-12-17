import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalJacobiIndex

/-! # Drop a positive factor from the squared index in a Jacobi identity -/

set_option autoImplicit false

namespace LeanProofs.IPRA.Analysis.RationalJacobi

open_ipra
open PairedDiscriminants (magnitude)
open RationalArgmin (denominator_positive)
open RationalPrimeValuation (nonzero)
open RationalSupMetric (denominatorOf)

variable {n : ℕ} {Γ : List (Fm PTm n)} {I z M Δ l δ : PTm n}

theorem index_limit (hm : Γ ⊢[PRAAx] le one M) (hd : Γ ⊢[PRAAx] le one Δ)
    (hz : Γ ⊢[PRAAx] le one z)
    (eq : Γ ⊢[PRAAx] pw (I*z) two*magnitude δ ≐ pw M two*pw Δ l*denominatorOf δ) :
    Γ ⊢[PRAAx] le one I ⋏ nonzero δ ⋏
      le (pw I two*magnitude δ) (pw M two*pw Δ l*denominatorOf δ) := by
  have positive := le_congr (.eqRefl one) eq.eqSymm
    (Common.one_le_mul _ _ (Common.one_le_mul _ _ (pw_one_le hm two) (pw_one_le hd l))
      (denominator_positive δ))
  have sq := le_congr (.eqRefl one) (Common.pw_two (I*z)) (OrderTactics.one_le_of_mul_left positive)
  have hi := OrderTactics.one_le_of_mul_left (OrderTactics.one_le_of_mul_left sq)
  have bound := le_congr (Common.mul_one_right I) (.eqRefl _) (mul_le_mul_left I hz)
  exact .andI hi (.andI (OrderTactics.one_le_of_mul_right positive)
    (le_congr (.eqRefl _) eq (mul_le_mul_right _ (pw_le_pw two bound))))

#print axioms index_limit

end LeanProofs.IPRA.Analysis.RationalJacobi
