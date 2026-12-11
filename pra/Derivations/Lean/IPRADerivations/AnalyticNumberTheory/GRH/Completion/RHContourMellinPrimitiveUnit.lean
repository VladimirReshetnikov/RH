import IPRADerivations.AnalyticNumberTheory.GRH.Primes.Windows.PrimeRemainderMellinPowerSum
import IPRADerivations.Analysis.RationalArithmetic.Complex.GaussianFieldTactics

/-! The primitive's mesh error uses the actual inverse bound. In
particular a large raw exponent denominator incurs no cost when its
inverse has unit norm bound. -/

set_option autoImplicit false
set_option maxHeartbeats 950000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.RHContourMellinPrimitiveUnit

open_ipra
open LeanProofs.IPRA.Analysis
open GaussianCoefficientNameBounds (unit unit_positive)
open GaussianEulerExponentCompactBounds (source)
open GaussianEulerIntegrandName (coefficient)
open GaussianEulerIntegrationByPartsParameterShift (shifted_coefficient)
open GaussianEulerPowerIncrement (curvature)
open GaussianGammaEulerHeadShift (shifted)
open GaussianNamedDifferenceQuotient (actual_inverse inverse separated)
open GaussianRationalDistanceOrder (distance_congr)
open GaussianRationalHorner (ofGaussian qmul)
open GaussianRationalMetric (bounded distanceBounded)
open GaussianRationalRoundedPower (multiply_distance_bound)
open GaussianRationalSyntheticDivision (qmul_congr)
open PrimeRemainderMellinPowerCell (clockCost)
open PrimeRemainderMellinPowerSum (dyadic_primitive primitiveDiff quadrature)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def meshCost (R T : PTm n) := T*(curvature R one T one+clockCost R T)

theorem dyadic_power (p z R B T a v N : PTm n)
    (sep : Γ ⊢[PRAAx] separated z B) (inv : Γ ⊢[PRAAx] bounded (inverse z B) one one)
    (src : Γ ⊢[PRAAx] source (shifted z B) R B one)
    (lo : Γ ⊢[PRAAx] le (unit v) a) (hi : Γ ⊢[PRAAx] le (a+N) (T*unit v))
    (room : Γ ⊢[PRAAx] le (R+one) a) (clock : Γ ⊢[PRAAx] le (v+v) p) :
    Γ ⊢[PRAAx] distanceBounded (primitiveDiff p z B a (unit v) N)
      (quadrature p z B a (unit v) N) (meshCost R T) (unit v) := by
  let I := inverse z B
  let c := coefficient (shifted z B) B
  let Q := quadrature p z B a (unit v) N
  have r : Γ ⊢[PRAAx] c ≐ ofGaussian z B :=
    (shifted_coefficient z B sep.andE₁).eqTrans
      ((GaussianReciprocalHorner.qadd_commutative _ _).eqTrans
        (GaussianRationalLinearProduct.add_sub_right _ _ (GaussianRationalHorner.ofGaussian_canonical _ _ sep.andE₁)))
  have cancel := (qmul_congr (.eqRefl I) r).eqTrans (actual_inverse z B sep)
  have eq : Γ ⊢[PRAAx] qmul I (qmul c Q) ≐ Q :=
    (GaussianReciprocalHorner.qmul_associative I c Q).eqSymm.eqTrans
      ((qmul_congr cancel (.eqRefl _)).eqTrans
        ((GaussianRationalPowerAlgebra.qmul_commutative _ _).eqTrans
          (GaussianReciprocalHorner.qmul_one_right Q (GaussianRationalFiniteSum.sum_canonical _ _ _))))
  exact distance_congr (.eqRefl _) eq (.eqRefl _) (.eqRefl _)
    (multiply_distance_bound I _ _ _ (unit v) (unit_positive v) inv
      (dyadic_primitive p z R B T a v N src lo hi room clock))

#print axioms dyadic_power

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.RHContourMellinPrimitiveUnit
