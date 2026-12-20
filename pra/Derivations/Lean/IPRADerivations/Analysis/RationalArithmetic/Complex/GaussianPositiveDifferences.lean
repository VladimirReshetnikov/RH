import IPRADerivations.Analysis.RationalArithmetic.Complex.GaussianPositiveRealArithmetic
import IPRADerivations.Analysis.RationalArithmetic.Complex.GaussianFieldTactics

/-! Order on Gaussian rational codes expressed by nonnegative real differences. -/

set_option autoImplicit false
set_option maxHeartbeats 400000

namespace LeanProofs.IPRA.Analysis.GaussianPositiveDifferences

open_ipra
open GaussianRationalMetric (qsub)
open GaussianRationalNaturalScale (naturalPoint natural_point_difference)
open GaussianPositiveRealArithmetic (positive positive_congr positive_natural positive_add)

variable {n : ℕ} {Γ : List (Fm PTm n)}

theorem natural_order (k d : PTm n) (hk : Γ ⊢[PRAAx] le k d) :
    Γ ⊢[PRAAx] positive (qsub (naturalPoint d) (naturalPoint k)) :=
  positive_congr (natural_point_difference (eq_add_of_le hk)).eqSymm (positive_natural _)

theorem positive_trans {x y z : PTm n}
    (a : Γ ⊢[PRAAx] positive (qsub x y)) (b : Γ ⊢[PRAAx] positive (qsub y z)) :
    Γ ⊢[PRAAx] positive (qsub x z) :=
  positive_congr (by ipra_gauss_eq) (positive_add _ _ a b)

#print axioms natural_order
#print axioms positive_trans

end LeanProofs.IPRA.Analysis.GaussianPositiveDifferences
