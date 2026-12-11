import IPRADerivations.Analysis.Names.Arithmetic.GaussianNameArithmetic
import IPRADerivations.Analysis.Polynomials.Products.Convolution.GaussianPolynomialConvolutionDifference
import IPRADerivations.Core.OrderTactics

/-! The ordinary undamped strip polynomial is the difference of the
stored Mellin product and the square of the stored Gamma polynomial. -/

set_option autoImplicit false

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TwistThetaOrdinaryStripResidual

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.SequenceComposition (length)
open GaussianCoefficientL1 (subCoefficients)
open GaussianNameArithmetic (product_distance)
open GaussianRationalDistanceOrder (distance_radius_mono distance_triangle_same)
open GaussianRationalHorner (evaluate qmul)
open GaussianRationalMetric (bounded distanceBounded qsub)
open GaussianRationalMonicCompanion (sub_length difference_evaluation)
open GaussianRationalPolynomialBuffers (leftPad pad_length pad_evaluation)
open GaussianRationalPolynomialProduct (product product_length product_evaluation)
open GaussianRationalSyntheticDivision (qsub_congr)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def degree (f m g : PTm n) : PTm n := (f+m)+(g+g)

def residual (F M G f m g : PTm n) : PTm n :=
  subCoefficients
    (leftPad (product F M f m) (g+g))
    (leftPad (product G G g g) (f+m)) (succ (degree f m g))

theorem residual_length (F M G f m g : PTm n) :
    Γ ⊢[PRAAx] length (residual F M G f m g) ≐ succ (degree f m g) :=
  sub_length _ _ _

/-- Padding the two products to a common finite length preserves their
evaluations before taking the coefficientwise difference. -/
theorem residual_evaluation (F M G f m g u : PTm n)
    (hF : Γ ⊢[PRAAx] length F ≐ succ f) (hM : Γ ⊢[PRAAx] length M ≐ succ m)
    (hG : Γ ⊢[PRAAx] length G ≐ succ g) :
    Γ ⊢[PRAAx] evaluate (residual F M G f m g) u ≐
      qsub (qmul (evaluate F u) (evaluate M u)) (qmul (evaluate G u) (evaluate G u)) := by
  dsimp only [residual, degree]
  have hp : Γ ⊢[PRAAx] length (leftPad (product F M f m) (g+g)) ≐ succ ((f+m)+(g+g)) :=
    (pad_length _ (g+g)).eqTrans ((congrAdd (.eqRefl _) (product_length F M f m)).eqTrans (by ipra_ring))
  have hq : Γ ⊢[PRAAx] length (leftPad (product G G g g) (f+m)) ≐ succ ((f+m)+(g+g)) :=
    (pad_length _ (f+m)).eqTrans ((congrAdd (.eqRefl _) (product_length G G g g)).eqTrans (by ipra_ring))
  exact (difference_evaluation _ _ _ u hp hq).eqTrans
    (qsub_congr ((pad_evaluation _ _ u).eqTrans (product_evaluation F M f m u hF hM))
      ((pad_evaluation _ _ u).eqTrans (product_evaluation G G g g u hG hG)))

/-- One additional unit of error pays for replacing the original Gamma
square in the ordinary right comparison. -/
theorem right_norm (F M G f m g u gamma C D A B t : PTm n)
    (hF : Γ ⊢[PRAAx] length F ≐ succ f) (hM : Γ ⊢[PRAAx] length M ≐ succ m)
    (hG : Γ ⊢[PRAAx] length G ≐ succ g)
    (hB : Γ ⊢[PRAAx] le one B) (ht : Γ ⊢[PRAAx] le one t)
    (hgamma : Γ ⊢[PRAAx] bounded gamma C one)
    (hStored : Γ ⊢[PRAAx] bounded (evaluate G u) D one)
    (near : Γ ⊢[PRAAx] distanceBounded gamma (evaluate G u) A B)
    (payment : Γ ⊢[PRAAx] le ((A*C+D*A)*t) B)
    (productNear : Γ ⊢[PRAAx] distanceBounded (qmul (evaluate F u) (evaluate M u))
      (qmul gamma gamma) (num 25) t) :
    Γ ⊢[PRAAx] bounded (evaluate (residual F M G f m g) u) (num 26) t := by
  have error := distance_radius_mono _ _ _ B one t hB ht (by ipra_le! with [payment])
    (product_distance gamma (evaluate G u) gamma (evaluate G u) A A B C D hB near near hgamma hStored)
  exact GaussianRationalReciprocal.bound_congr (residual_evaluation F M G f m g u hF hM hG).eqSymm
    (by ipra_ring) (.eqRefl t) (distance_triangle_same _ _ _ (num 25) one t ht productNear error)

#print axioms residual_evaluation
#print axioms right_norm

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TwistThetaOrdinaryStripResidual
