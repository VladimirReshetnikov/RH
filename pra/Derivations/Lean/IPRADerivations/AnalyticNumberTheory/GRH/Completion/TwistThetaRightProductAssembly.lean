import IPRADerivations.Analysis.Names.Arithmetic.GaussianNameArithmetic
import IPRADerivations.Analysis.RationalArithmetic.Powers.GaussianPowers.GaussianRationalRoundedPower
import IPRADerivations.Core.OrderTactics

/-! Combine right-edge finite grid, Gamma, and Dirichlet reciprocal comparisons. -/

set_option autoImplicit false

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TwistThetaRightProductAssembly

open_ipra
open LeanProofs.IPRA.Analysis
open GaussianCoefficientNameBounds (bounded_radius_mono)
open GaussianNameArithmetic (product_distance)
open GaussianRationalDistanceOrder (distance_congr distance_triangle_same distance_radius_mono norm_from_distance_same)
open GaussianRationalHorner (qmul qmul_canonical)
open GaussianRationalMetric (bounded distanceBounded)
open GaussianRationalPowerAlgebra (qmul_commutative qmul_shuffle)
open GaussianRationalReciprocal (bounded_product_one qone)
open GaussianRationalRoundedPower (distance_mul_left_one)
open GaussianReciprocalHorner (qmul_one_right)

variable {n : ℕ} {Γ : List (Fm PTm n)}

/-- Substitute the actual Gamma observation in a factored finite grid. -/
private theorem replace_gamma (L J G A C P : PTm n)
    (hP : Γ ⊢[PRAAx] le one P) (cap : Γ ⊢[PRAAx] bounded A C one)
    (grid : Γ ⊢[PRAAx] distanceBounded L (qmul J A) one P)
    (gamma : Γ ⊢[PRAAx] distanceBounded J G one P) :
    Γ ⊢[PRAAx] distanceBounded L (qmul G A) (one+C) P :=
  distance_triangle_same _ _ _ _ _ _ hP grid
    (distance_congr (qmul_commutative A J) (qmul_commutative A G) (Common.mul_one_right C) (.eqRefl _)
      (distance_mul_left_one hP cap gamma))

def productError (C M : PTm n) : PTm n := (one+C)*(two*(M*C)+(one+C))+M*M

/-- The two literal right grids multiply to the Gamma square within
the combined grid, Gamma, and reciprocal-prefix comparison errors. -/
theorem right_grid_product (L R J G A B C M P : PTm n)
    (hP : Γ ⊢[PRAAx] le one P) (aCap : Γ ⊢[PRAAx] bounded A C one)
    (bCap : Γ ⊢[PRAAx] bounded B C one) (gCap : Γ ⊢[PRAAx] bounded G M one)
    (left : Γ ⊢[PRAAx] distanceBounded L (qmul J A) one P)
    (right : Γ ⊢[PRAAx] distanceBounded R (qmul J B) one P)
    (gamma : Γ ⊢[PRAAx] distanceBounded J G one P)
    (inverse : Γ ⊢[PRAAx] distanceBounded (qmul A B) qone one P) :
    Γ ⊢[PRAAx] distanceBounded (qmul L R) (qmul G G) (productError C M) P := by
  let E := one+C
  let N := M*C
  have nearR := replace_gamma R J G B C P hP bCap right gamma
  have actual : Γ ⊢[PRAAx] bounded R (N+E) one :=
    bounded_radius_mono _ _ _ _ _ hP (le_refl one)
      (le_congr (by dsimp only [E]; ipra_ring) (by ipra_ring) (add_le_add₂ (le_congr (Common.mul_one_right E) (.eqRefl _) (mul_le_mul_left E hP)) (le_refl (N*P))))
      (norm_from_distance_same hP nearR (bounded_radius_mono _ _ _ _ _ (le_refl one) hP
        (le_congr (.eqRefl _) (Common.mul_one_right (N*P)).eqSymm (le_refl _)) (bounded_product_one gCap bCap)))
  exact distance_congr (.eqRefl _) (.eqRefl _) (by dsimp only [productError, E, N]; ipra_ring) (.eqRefl _)
    (distance_triangle_same _ _ _ _ _ _ hP
      (distance_congr (.eqRefl _) (qmul_shuffle G A G B) (.eqRefl _) (.eqRefl _)
        (product_distance _ _ _ _ E E P (N+E) N hP (replace_gamma L J G A C P hP aCap left gamma)
          nearR actual (bounded_product_one gCap aCap)))
      (distance_congr (.eqRefl _) (qmul_one_right (qmul G G) (qmul_canonical G G)) (Common.mul_one_right (M*M)) (.eqRefl _)
        (distance_mul_left_one hP (bounded_product_one gCap gCap) inverse)))

#print axioms right_grid_product

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TwistThetaRightProductAssembly
