import IPRADerivations.Core.EvalTactics
import IPRADerivations.Analysis.Integration.Moments.Even.GaussianFourierMomentRelation
import IPRADerivations.Analysis.Euler.Integration.Decay.Damping.GaussianEulerDampedTimeRate
import IPRADerivations.Analysis.Exponential.Estimates.GaussianRationalExponentialTangent

/-! Cancelling the positive rational Gaussian slope gives the first
Fourier moment as an imaginary multiple of the zeroth moment. The
operation keeps the explicit input error denominator. -/

set_option autoImplicit false

namespace LeanProofs.IPRA.Analysis.GaussianFourierMomentSolve

open_ipra
open GaussianCompactRiemannName (fraction_congr)
open GaussianDominantPairAlgebra (radius_bounded)
open GaussianEulerDampedTimeRate (fraction_product)
open GaussianEulerDecayFactorBounds (fraction_is_radius_point)
open GaussianEulerIntegrandName (decayPoint)
open GaussianFourierPhasePoint (point)
open GaussianPositiveRationalLogarithm (fraction)
open GaussianRationalCoefficientScaling (qmul_add)
open GaussianRationalDistanceOrder (distance_symmetric)
open GaussianRationalExponentialTangent (fraction_one)
open GaussianRationalHorner (qadd qmul positive_product)
open GaussianRationalMatrixFiniteSums (minusOne negative_as_minusOne)
open GaussianRationalMetric (bounded distanceBounded qnegative)
open GaussianRationalPowerAlgebra (qmul_commutative)
open GaussianRationalReciprocal (bound_congr bounded_product)
open GaussianRationalSyntheticDivision (qadd_congr qmul_congr qone)
open GaussianReciprocalHorner (qmul_associative)
open MetricTactics (qnegative_congr)

variable {n : ℕ} {Γ : List (Fm PTm n)}

/-- A small residual for the two Fourier moments gives the first moment
by multiplying the literal phase argument by the inverse Gaussian
slope. This comparison uses the same original quadratures. -/
theorem first_moment_near (k b c d mass first A B : PTm n)
    (hc : Γ ⊢[PRAAx] le one c) (hd : Γ ⊢[PRAAx] le one d) (hB : Γ ⊢[PRAAx] le one B)
    (h : Γ ⊢[PRAAx] bounded (qadd (qmul (point false k b) mass) (qmul (decayPoint (two*c) d) first)) A B) :
    let scale := fraction d (two*c)
    Γ ⊢[PRAAx] distanceBounded first (qmul (qmul scale (point false k b)) mass) (d*A) ((two*c)*B) := by
  intro scale
  let e := two*c
  let a := fraction e d
  let w := point false k b
  let α := decayPoint e d
  let Z := qmul (qmul scale w) mass
  have he := positive_product (Γ := Γ) two c Common.one_le_two hc
  have hB' := positive_product (Γ := Γ) e B he hB
  have hScale : Γ ⊢[PRAAx] bounded scale d e :=
    bound_congr (fraction_is_radius_point d e he).eqSymm (.eqRefl _) (.eqRefl _) (radius_bounded d e he)
  have inverse : Γ ⊢[PRAAx] qmul scale a ≐ qone :=
    (fraction_product d e e d he hd).eqTrans
      ((fraction_congr _ _ _ _ (.eqRefl _) (mul_comm e d)).eqTrans (fraction_one (d*e) (positive_product _ _ hd he)))
  have swap : Γ ⊢[PRAAx] qmul scale (qmul minusOne a) ≐ qmul minusOne (qmul scale a) :=
    (qmul_associative scale minusOne a).eqSymm.eqTrans
      ((qmul_congr (qmul_commutative scale minusOne) (.eqRefl a)).eqTrans (qmul_associative minusOne scale a))
  have signed : Γ ⊢[PRAAx] qmul scale α ≐ minusOne :=
    (qmul_congr (.eqRefl scale) (negative_as_minusOne a)).eqTrans (swap.eqTrans
      ((qmul_congr (.eqRefl minusOne) inverse).eqTrans
        (GaussianReciprocalHorner.qmul_one_right minusOne (GaussianRationalMetric.qnegative_canonical _))))
  have positive : Γ ⊢[PRAAx] qmul scale (qmul w mass) ≐ Z := (qmul_associative _ _ _).eqSymm
  have negative : Γ ⊢[PRAAx] qmul scale (qmul α first) ≐ qnegative first :=
    (qmul_associative _ _ _).eqSymm.eqTrans
      ((qmul_congr signed (.eqRefl first)).eqTrans (negative_as_minusOne first).eqSymm)
  have read := (qmul_add (Γ := Γ) scale (qmul w mass) (qmul α first)).eqTrans (qadd_congr positive negative)
  have near := bound_congr read (.eqRefl _) (.eqRefl _)
    (bounded_product scale _ d e A B he hB hScale h)
  exact distance_symmetric _ _ _ _ hB' near

#print axioms first_moment_near

end LeanProofs.IPRA.Analysis.GaussianFourierMomentSolve
