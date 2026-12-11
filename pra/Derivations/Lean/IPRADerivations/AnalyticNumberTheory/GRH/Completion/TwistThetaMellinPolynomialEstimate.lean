import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TwistThetaMellinPolynomial
import IPRADerivations.Analysis.Names.Arithmetic.GaussianNameArithmetic
import IPRADerivations.Analysis.RationalArithmetic.Complex.GaussianFieldTactics

/-! Transport bounded component errors through the stored Mellin polynomial. -/

set_option autoImplicit false

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TwistThetaMellinPolynomialEstimate

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.SequenceComposition (length)
open GaussianNameArithmetic (product_distance)
open GaussianRationalDistanceOrder (distance_congr distance_symmetric)
open GaussianRationalHorner (evaluate qadd qmul)
open GaussianRationalMetric (bounded distanceBounded qsub)
open GaussianRationalReciprocal (bound_congr)
open TwistThetaMellinPolynomial (errorPolynomial error_evaluation)

variable {n : ℕ} {Γ : List (Fm PTm n)}

/-- Compare the stored polynomial with the original completed value times
its original mollifier, minus the original Gamma square. -/
theorem error_distance (F M G K z f m g D Ef Em Eg Cf Cm Cg : PTm n)
    (hF : Γ ⊢[PRAAx] length F ≐ succ K) (hM : Γ ⊢[PRAAx] length M ≐ succ K)
    (hG : Γ ⊢[PRAAx] length G ≐ succ K) (hD : Γ ⊢[PRAAx] le one D)
    (hf : Γ ⊢[PRAAx] distanceBounded (evaluate F z) f Ef D)
    (hm : Γ ⊢[PRAAx] distanceBounded (evaluate M z) m Em D)
    (hg : Γ ⊢[PRAAx] distanceBounded (evaluate G z) g Eg D)
    (hfBound : Γ ⊢[PRAAx] bounded f Cf one)
    (hmBound : Γ ⊢[PRAAx] bounded (evaluate M z) Cm one)
    (hgBound : Γ ⊢[PRAAx] bounded g Cg one)
    (hGBound : Γ ⊢[PRAAx] bounded (evaluate G z) Cg one) :
    Γ ⊢[PRAAx] distanceBounded (evaluate (errorPolynomial F M G K) z)
      (qsub (qmul f m) (qmul g g)) (Ef*Cm+Cf*Em+two*Eg*Cg) D := by
  let a := qmul (evaluate F z) (evaluate M z)
  let b := qmul f m
  let c := qmul (evaluate G z) (evaluate G z)
  let d := qmul g g
  have mul := product_distance _ _ _ _ Ef Em D Cm Cf hD hf hm hmBound hfBound
  have square := product_distance _ _ _ _ Eg Eg D Cg Cg hD hg hg hGBound hgBound
  have combined := GaussianRationalPowerDifference.bounded_sum_same _ _ _ _ _ hD mul
    (distance_symmetric c d _ _ hD square)
  have algebra : Γ ⊢[PRAAx] qadd (qsub a b) (qsub d c) ≐ qsub (qsub a c) (qsub b d) := by ipra_gauss_eq
  exact bound_congr algebra (by ipra_ring) (.eqRefl _)
    (show Γ ⊢[PRAAx] bounded (qadd (qsub a b) (qsub d c)) _ D from combined)
    |> distance_congr (error_evaluation F M G K z hF hM hG).eqSymm (.eqRefl _) (.eqRefl _) (.eqRefl _)

#print axioms error_distance

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TwistThetaMellinPolynomialEstimate
