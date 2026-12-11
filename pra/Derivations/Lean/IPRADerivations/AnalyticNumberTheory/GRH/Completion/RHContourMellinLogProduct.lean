import IPRADerivations.Analysis.Series.Telescoping.GaussianRationalParameterTelescope
import IPRADerivations.Analysis.RationalArithmetic.Complex.GaussianFieldTactics

/-! Discrete product rule for the primitive of a power multiplied
by the original logarithm samples. -/

set_option autoImplicit false
set_option maxHeartbeats 900000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.RHContourMellinLogProduct

open_ipra
open LeanProofs.IPRA.Analysis
open GaussianNameArithmetic (sum_distance)
open GaussianRationalDistanceOrder (distance_congr distance_triangle_same)
open GaussianRationalFiniteSum (sum)
open GaussianRationalHorner (qadd qmul)
open GaussianRationalMetric (bounded distanceBounded qsub)
open GaussianRationalParameterTelescope (forward forward_sum)
open GaussianRationalRiemannRefinement (termsDistance)
open GaussianRationalRoundedPower (distance_mul_left_one)

variable {n : ℕ} {Γ : List (Fm PTm n)}

theorem step (X Y L M V S Q P A B C E F D : PTm n)
    (hD : Γ ⊢[PRAAx] le one D) (hY : Γ ⊢[PRAAx] bounded Y A one) (hL : Γ ⊢[PRAAx] bounded L B one)
    (power : Γ ⊢[PRAAx] distanceBounded (qsub Y X) V C D)
    (log : Γ ⊢[PRAAx] distanceBounded (qsub M L) S E D)
    (rest : Γ ⊢[PRAAx] distanceBounded (qmul Y S) P F D) :
    let Q' := qmul L V
    (Γ ⊢[PRAAx] Q' ≐ Q) →
    (Γ ⊢[PRAAx] distanceBounded (qsub (qmul Y M) (qmul X L)) (qadd Q P) (B*C+(A*E+F)) D) := by
  intro Q' read
  have rule : Γ ⊢[PRAAx] qsub (qmul Y M) (qmul X L) ≐
      qadd (qmul L (qsub Y X)) (qmul Y (qsub M L)) := by ipra_gauss_eq
  have near := distance_mul_left_one hD hL power
  have correction := distance_triangle_same _ _ _ _ _ _ hD (distance_mul_left_one hD hY log) rest
  exact distance_congr rule.eqSymm
    (GaussianRationalSyntheticDivision.qadd_congr read (.eqRefl _)) (.eqRefl _) (.eqRefl _)
    (sum_distance _ _ _ _ _ _ _ hD near correction)

theorem telescope (productBody targetBody : PTm 2) (N x y A D : PTm n)
    (hD : Γ ⊢[PRAAx] le one D) (rows : Γ ⊢[PRAAx] termsDistance (forward productBody) targetBody N x y A D) :
    Γ ⊢[PRAAx] distanceBounded (qsub (inst2 productBody N x) (inst2 productBody zero x))
      (sum targetBody N y) (N*A) D :=
  distance_congr (forward_sum productBody N x) (.eqRefl _) (.eqRefl _) (.eqRefl _)
    (GaussianRationalRiemannRefinement.sum_distance _ _ _ _ _ _ _ hD rows)

#print axioms step
#print axioms telescope

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.RHContourMellinLogProduct
