import IPRADerivations.Algebra.FiniteSeries.FourierRows
import IPRADerivations.Algebra.FiniteSeries.TwistDescent
import IPRADerivations.Algebra.FiniteSeries.LinearRetraction

/-! # The identity as a split linear coefficient map -/

set_option autoImplicit false

namespace LeanProofs.IPRA.Algebra.FiniteSeries

open_ipra

variable [Coefficients] {n : ℕ} {Γ : List (Fm PTm n)}

theorem identity_split_linear (q F R S x y : PTm n)
    (hF : Γ ⊢[PRAAx] le one F) (hR : Γ ⊢[PRAAx] lt R (pw q F)) :
    Γ ⊢[PRAAx] splitCoeffMap (var 0) (var 0) q F R S F R S x y ⋏
      coeffLinear (var 0) (var 0) q F R S F R S x y :=
  .andI (.andI hF (.andI hR (.andI (coeff_hom_identity _ _ _ _ _)
    (.andI (.allI (.impI (.eqRefl _))) (.allI (hom_scale_identity _ _ _ _))))))
    (.andI (.eqRefl _) (.andI (.allI (.allI (.eqRefl _))) (.allI (.allI (.eqRefl _)))))

#print axioms identity_split_linear

end LeanProofs.IPRA.Algebra.FiniteSeries
