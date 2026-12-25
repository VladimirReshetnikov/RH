import IPRADerivations.Analysis.RationalArithmetic.Powers.GaussianPowers.GaussianRationalProductApproximation

/-! # Reducing one power in a product of two scaled values

For w^N close to a and x y close to b, the product of w^u x and
w^v y at u+v=s+N is close to w^s times any approximation to a b. -/

set_option autoImplicit false
set_option maxRecDepth 12000
set_option maxHeartbeats 900000

namespace LeanProofs.IPRA.Analysis.GaussianRationalRoundedPower

open_ipra
open GaussianRationalDistanceOrder (distance_congr)
open GaussianRationalHorner (qmul)
open GaussianRationalMetric (bounded distanceBounded)
open GaussianRationalPowerAlgebra (power_add qmul_shuffle)
open GaussianRationalReciprocal (power powerF)
open GaussianRationalSyntheticDivision (qmul_congr)
open GaussianReciprocalHorner (qmul_associative)

variable {n : ℕ} {Γ : List (Fm PTm n)}
variable {w u v s N x y a b z A B C M L R Q : PTm n}

theorem scaled_product (w u v x y : PTm n) :
    Γ ⊢[PRAAx] qmul (qmul (power w u) x) (qmul (power w v) y) ≐
      qmul (power w (u+v)) (qmul x y) :=
  (qmul_shuffle _ _ _ _).eqTrans (qmul_congr (power_add _ _ _).eqSymm (.eqRefl _))

theorem reduce_power_product (hQ : Γ ⊢[PRAAx] le one Q)
    (e : Γ ⊢[PRAAx] u+v ≐ s+N) (hs : Γ ⊢[PRAAx] bounded (power w s) R one)
    (hxy : Γ ⊢[PRAAx] bounded (qmul x y) L one) (ha : Γ ⊢[PRAAx] bounded a M one)
    (dw : Γ ⊢[PRAAx] distanceBounded (power w N) a A Q)
    (dxy : Γ ⊢[PRAAx] distanceBounded (qmul x y) b B Q)
    (dz : Γ ⊢[PRAAx] distanceBounded (qmul a b) z C Q) :
    Γ ⊢[PRAAx] distanceBounded (qmul (qmul (power w u) x) (qmul (power w v) y))
      (qmul (power w s) z) (R*(L*A+M*B+C)) Q := by
  have base := distance_product_approximation hQ hxy ha dw dxy dz
  have eq := (congrAp2 powerF e (.eqRefl w)).eqTrans (power_add w s N)
  have prod := (scaled_product w u v x y (Γ := Γ)).eqTrans
    ((qmul_congr eq (.eqRefl _)).eqTrans (qmul_associative _ _ _))
  exact distance_congr prod.eqSymm (.eqRefl _) (.eqRefl _) (.eqRefl _)
    (distance_mul_left_one hQ hs base)

#print axioms scaled_product
#print axioms reduce_power_product

end LeanProofs.IPRA.Analysis.GaussianRationalRoundedPower
