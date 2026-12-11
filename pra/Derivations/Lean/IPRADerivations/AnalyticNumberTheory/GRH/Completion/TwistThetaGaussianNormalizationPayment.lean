import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TwistThetaGaussianUniformCoefficientBudget

/-! Independent payments for the Gaussian weight, frozen π, and
integral observations. The rates are uniform over a retained prefix. -/

set_option autoImplicit false

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TwistThetaGaussianNormalizationPayment

open_ipra
open LeanProofs.IPRA.Analysis
open GaussianCoefficientNameBounds (unit unit_positive)
open TwistThetaGaussianUniformCoefficientBudget (argumentCost spatialError reciprocalError reciprocalUnits massError massUnits)
open TwistThetaReciprocalGaussianCoefficient (coefficientError coefficientUnits)
open TwistThetaSqrtPiSnapshot (rootDenominator)

variable {n : ℕ} {Γ : List (Fm PTm n)}
local notation "𝔞" t:max => Groth.ι (Q.mk _ t)

def spatialCost (A x : PTm n) : PTm n := num 48*(A*A)+(num 8*(A*A)+argumentCost A x)+num 22

def reciprocalCost (A x L : PTm n) : PTm n :=
  two*L+(two*L+num 12)+num 192*L*(A*A)+L*(num 32*(A*A)+argumentCost A x)+num 22*L

theorem spatial_paid (p h q A x W : PTm n)
    (root : Γ ⊢[PRAAx] le (W*spatialCost A x) (rootDenominator h))
    (pi : Γ ⊢[PRAAx] le (W*spatialCost A x) (unit q))
    (value : Γ ⊢[PRAAx] le (W*spatialCost A x) (unit p)) :
    Γ ⊢[PRAAx] le (spatialError p h q A x*W) (num 3*coefficientUnits p h q) := by
  let B := rootDenominator h
  let H := unit q
  let P := unit p
  let X := A*A
  let C := argumentCost A x
  change Γ ⊢[PRAAx] le (W*(num 48*X+(num 8*X+C)+num 22)) B at root
  change Γ ⊢[PRAAx] le (W*(num 48*X+(num 8*X+C)+num 22)) H at pi
  change Γ ⊢[PRAAx] le (W*(num 48*X+(num 8*X+C)+num 22)) P at value
  have first : Γ ⊢[PRAAx] le (num 48*X*W) B := by ipra_le sl root+𝔞 W*(8*𝔞 X+𝔞 C+22)
  have second : Γ ⊢[PRAAx] le ((num 8*X+C)*W) H := by ipra_le sl pi+𝔞 W*(48*𝔞 X+22)
  have last : Γ ⊢[PRAAx] le (num 22*W) P := by ipra_le sl value+𝔞 W*(56*𝔞 X+𝔞 C)
  change Γ ⊢[PRAAx] le (((num 8*(num 6*H+B)*X*H+C*(B*H))*P+num 22*(B*H)*H)*W) (num 3*(B*H*H*P))
  ipra_le (𝔞 H)^2*𝔞 P*sl first+𝔞 B*𝔞 H*𝔞 P*sl second+𝔞 B*(𝔞 H)^2*sl last

theorem reciprocal_paid (p r h q A x L W : PTm n)
    (root : Γ ⊢[PRAAx] le (W*reciprocalCost A x L) (rootDenominator h))
    (snapshot : Γ ⊢[PRAAx] le (W*reciprocalCost A x L) (unit h))
    (reference : Γ ⊢[PRAAx] le (W*reciprocalCost A x L) (unit r))
    (pi : Γ ⊢[PRAAx] le (W*reciprocalCost A x L) (unit q))
    (value : Γ ⊢[PRAAx] le (W*reciprocalCost A x L) (unit p)) :
    Γ ⊢[PRAAx] le (reciprocalError p r h q A x L*W) (num 5*reciprocalUnits p r h q) := by
  let B := rootDenominator h
  let H := unit q
  let P := unit p
  let J := unit r
  let G := unit h
  let X := A*A
  let C := argumentCost A x
  let a := two*L
  let b := two*L+num 12
  let c := num 192*L*X
  let d := L*(num 32*X+C)
  let e := num 22*L
  change Γ ⊢[PRAAx] le (W*(a+b+c+d+e)) B at root
  change Γ ⊢[PRAAx] le (W*(a+b+c+d+e)) G at snapshot
  change Γ ⊢[PRAAx] le (W*(a+b+c+d+e)) J at reference
  change Γ ⊢[PRAAx] le (W*(a+b+c+d+e)) H at pi
  change Γ ⊢[PRAAx] le (W*(a+b+c+d+e)) P at value
  have first : Γ ⊢[PRAAx] le (a*W) G := by ipra_le sl snapshot+𝔞 W*(𝔞 b+𝔞 c+𝔞 d+𝔞 e)
  have second : Γ ⊢[PRAAx] le (b*W) J := by ipra_le sl reference+𝔞 W*(𝔞 a+𝔞 c+𝔞 d+𝔞 e)
  have third : Γ ⊢[PRAAx] le (c*W) B := by ipra_le sl root+𝔞 W*(𝔞 a+𝔞 b+𝔞 d+𝔞 e)
  have fourth : Γ ⊢[PRAAx] le (d*W) H := by ipra_le sl pi+𝔞 W*(𝔞 a+𝔞 b+𝔞 c+𝔞 e)
  have last : Γ ⊢[PRAAx] le (e*W) P := by ipra_le sl value+𝔞 W*(𝔞 a+𝔞 b+𝔞 c+𝔞 d)
  change Γ ⊢[PRAAx] le
    ((two*(L*(J+G)+num 6*G)*(B*H*H*P)+
      L*((num 8*(num 4*(num 6*H+B))*X*H+C*(B*H))*P+num 22*(B*H)*H)*(J*G))*W)
    (num 5*(J*G*(B*H*H*P)))
  dsimp only [a, b, c, d, e] at first second third fourth last
  ipra_le 𝔞 J*𝔞 B*(𝔞 H)^2*𝔞 P*sl first+𝔞 G*𝔞 B*(𝔞 H)^2*𝔞 P*sl second+
    𝔞 J*𝔞 G*(𝔞 H)^2*𝔞 P*sl third+𝔞 J*𝔞 G*𝔞 B*𝔞 H*𝔞 P*sl fourth+
    𝔞 J*𝔞 G*𝔞 B*(𝔞 H)^2*sl last

#print axioms spatial_paid
#print axioms reciprocal_paid

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TwistThetaGaussianNormalizationPayment
