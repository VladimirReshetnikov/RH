import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TwistThetaOrdinaryStoredResidual
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TwistThetaTableMargin

/-! Transfer the bound on the stored ordinary strip residual to the
product comparison consumed by the literal finite table margin. -/

set_option autoImplicit false

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TwistThetaOrdinaryTargetTableMargin

open_ipra
open LeanProofs.IPRA.Analysis
open GaussianNameArithmetic (product_distance)
open GaussianRationalDistanceOrder (distance_congr distance_radius_mono)
open GaussianRationalHorner (evaluate qmul positive_product)
open GaussianRationalLowerBounds (lower)
open GaussianRationalMetric (bounded distanceBounded)
open GaussianRationalPowerAlgebra (qmul_commutative)
open GaussianRationalRoundedPower (distance_mul_left_one)
open GaussianReciprocalHorner (qmul_associative)
open TwistChoiceCount (gammaExponent)
open TwistThetaFixedMargin (marginAtWidth)
open TwistThetaOrdinaryStoredResidual (storedGamma storedResidual stored_residual_at)
open TwistThetaOrdinaryUniformRight (storedPolynomials)
open TwistThetaTableMargin (literal_table_margin tableErrorDen)

variable {n : ℕ} {Γ : List (Fm PTm n)}

/-- On the actual stored polynomials, the remaining completed-value
comparison and the Gamma observation comparison enter the original
table certificate with their stated errors. -/
theorem table_margin_at_target
    (d t z Y u g l correction tableValue q W h G₀ G₁ A A₀ E E₀ R R₀ : PTm n)
    (hA₀ : Γ ⊢[PRAAx] le one A₀) (hE₀ : Γ ⊢[PRAAx] le one E₀) (hR₀ : Γ ⊢[PRAAx] le one R₀)
    (threshold : Γ ⊢[PRAAx] le (num 100*pw two (two*gammaExponent h)) ((q*W)*(q*W))) :
    let S := (q*W)*(q*W)
    let C := S+num 3
    let P := storedPolynomials d t z Y C
    let F := evaluate P.1 u
    let M := evaluate P.2 u
    let G := evaluate (storedGamma t z Y C) u
    (Γ ⊢[PRAAx] lower g one (pw two (gammaExponent h))) →
    (Γ ⊢[PRAAx] bounded M C one) →
    (Γ ⊢[PRAAx] bounded g G₀ one) →
    (Γ ⊢[PRAAx] bounded G G₁ one) →
    (Γ ⊢[PRAAx] distanceBounded (qmul g l) F E E₀) →
    (Γ ⊢[PRAAx] distanceBounded G g A A₀) →
    (Γ ⊢[PRAAx] bounded (evaluate (storedResidual d t z Y C) u) R R₀) →
    (Γ ⊢[PRAAx] le (((E*C*R₀+R*E₀)*A₀+(A*G₁+G₀*A)*(E₀*R₀))*S)
      (num 25*((E₀*R₀)*A₀))) →
    (Γ ⊢[PRAAx] lower correction one (pw two (two*q))) →
    (Γ ⊢[PRAAx] distanceBounded (qmul l correction) tableValue one (tableErrorDen q W h)) →
    (Γ ⊢[PRAAx] lower tableValue (num 4) (marginAtWidth q W h)) := by
  intro S C P F M G gamma mollifier originalCap storedCap fullApprox gammaApprox residual funding factors tableError
  have first := distance_mul_left_one hE₀ mollifier fullApprox
  have left : Γ ⊢[PRAAx] qmul M (qmul g l) ≐ qmul g (qmul l M) :=
    (qmul_commutative M (qmul g l)).eqTrans (qmul_associative g l M)
  have first' := distance_congr left (qmul_commutative M F) (mul_comm C E) (.eqRefl E₀) first
  have middle : Γ ⊢[PRAAx] distanceBounded (qmul F M) (qmul G G) R R₀ :=
    GaussianRationalReciprocal.bound_congr (stored_residual_at d t z Y C u) (.eqRefl _) (.eqRefl _) residual
  have last := product_distance G g G g A A A₀ G₁ G₀ hA₀ gammaApprox gammaApprox storedCap originalCap
  have path := GaussianReconstructionRoots.distance_triangle _ _ _ _ _ _ _ hE₀ hR₀ first' middle
  have hD := positive_product _ _ hE₀ hR₀
  have all := GaussianReconstructionRoots.distance_triangle _ _ _ _ _ _ _ hD hA₀ path last
  have hS : Γ ⊢[PRAAx] le one S := le_trans (by ipra_pos) threshold
  have error := distance_radius_mono _ _ _ _ _ _ (positive_product _ _ hD hA₀) hS funding all
  exact literal_table_margin g l M correction tableValue q W h threshold gamma mollifier error factors tableError

#print axioms table_margin_at_target

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TwistThetaOrdinaryTargetTableMargin
