import IPRADerivations.Analysis.RationalArithmetic.Distances.MetricTactics
import IPRADerivations.Analysis.RationalArithmetic.Powers.GaussianPowers.GaussianRationalPowerAlgebra
import IPRADerivations.Analysis.RationalArithmetic.Powers.GaussianPowers.GaussianRationalRoundedPower

/-! # A product with two perturbed factors and a final approximation -/

set_option autoImplicit false
set_option maxRecDepth 10000
set_option maxHeartbeats 800000

namespace LeanProofs.IPRA.Analysis.GaussianRationalRoundedPower

open_ipra
open GaussianRationalDistanceOrder (distance_congr)
open GaussianRationalHorner (qmul)
open GaussianRationalMetric (bounded distanceBounded)
open GaussianRationalPowerAlgebra (qmul_commutative)

variable {n : ℕ} {Γ : List (Fm PTm n)} {x y u v z A B C M N Q : PTm n}

theorem distance_mul_right_one (hQ : Γ ⊢[PRAAx] le one Q)
    (hy : Γ ⊢[PRAAx] bounded y N one) (dx : Γ ⊢[PRAAx] distanceBounded x u A Q) :
    Γ ⊢[PRAAx] distanceBounded (qmul x y) (qmul u y) (N*A) Q :=
  distance_congr (qmul_commutative y x) (qmul_commutative y u) (.eqRefl _) (.eqRefl _)
    (distance_mul_left_one hQ hy dx)

/-- Only the inner pair of factors used along the path x y → u y → u v
needs bounds. All three errors are measured at the same precision. -/
theorem distance_product_approximation (hQ : Γ ⊢[PRAAx] le one Q)
    (hy : Γ ⊢[PRAAx] bounded y N one) (hu : Γ ⊢[PRAAx] bounded u M one)
    (dx : Γ ⊢[PRAAx] distanceBounded x u A Q) (dy : Γ ⊢[PRAAx] distanceBounded y v B Q)
    (dz : Γ ⊢[PRAAx] distanceBounded (qmul u v) z C Q) :
    Γ ⊢[PRAAx] distanceBounded (qmul x y) z (N*A+M*B+C) Q := by
  have left := distance_mul_right_one hQ hy dx
  have right := distance_mul_left_one hQ hu dy
  ipra_metric_chain [left, right, dz] with [hQ]

#print axioms distance_mul_right_one
#print axioms distance_product_approximation

end LeanProofs.IPRA.Analysis.GaussianRationalRoundedPower
