import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalVacuumFourierPeriodRows
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalVacuumQuadraticGaussSquare

/-! The integral-coordinate multiplication law is realized cofinally
by the literal sampled basis `(1 + G)/2`. -/

set_option autoImplicit false
set_option maxHeartbeats 290000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalVacuumFourierBasisRelation

open_ipra
open LeanProofs.IPRA.Analysis
open GaussianDominantPairAlgebra (radiusPoint radiusNumerator radius_bounded)
open GaussianEuclideanDistanceName (fraction)
open GaussianRationalHorner (qadd qmul)
open GaussianRationalMetric (distanceBounded qsub qnegative)
open GaussianRationalNaturalScale (naturalPoint natural_point_add natural_point_mul)
open GaussianRationalReciprocal (bound_congr bounded_product)
open GaussianRationalSyntheticDivision (qone qmul_congr)
open RationalGaussianEmbedding (embed)
open TerminalVacuumFourierPeriodRows (basisConstant basis_constant)
open TerminalVacuumFourierTorsionCoordinate (integralBasis)
open TerminalVacuumQuadraticGaussSquare (squareClock signed_square_paid)
open TwistThetaOrdinaryGaussRows (gaussSum)

variable {n : ℕ} {Γ : List (Fm PTm n)}

private theorem basis_residual (d p : PTm n) (class7 : Γ ⊢[PRAAx] rem d (num 8) ≐ num 7) :
    let w := integralBasis d p
    let G := gaussSum d p
    Γ ⊢[PRAAx] qsub (qmul w w) (qsub w (naturalPoint (basisConstant d))) ≐
      qmul (radiusPoint one (num 4)) (qsub (qmul G G) (qnegative (embed (fraction d one)))) := by
  intro w G
  have split : Γ ⊢[PRAAx] qadd qone (naturalPoint d) ≐ naturalPoint (num 4*basisConstant d) := by
    have e₀ : Γ ⊢[PRAAx] naturalPoint one ≐ qone := by ipra_gauss_eq using [naturalPoint]
    have e₁ : Γ ⊢[PRAAx] one+d ≐ num 4*basisConstant d :=
      (by ipra_ring : Γ ⊢[PRAAx] one+d ≐ succ d).eqTrans (basis_constant d class7).eqSymm
    have e₂ : Γ ⊢[PRAAx] naturalPoint (one+d) ≐ naturalPoint (num 4*basisConstant d) := by
      ipra_congr (naturalPoint (var 0) : PTm 1) with [e₁] using [GaussianRationalNaturalScale.subst_naturalPoint]
    exact (GaussianRationalSyntheticDivision.qadd_congr e₀.eqSymm (.eqRefl _)).eqTrans
      ((natural_point_add one d).eqTrans e₂)
  have split' := split.eqTrans (natural_point_mul (num 4) (basisConstant d)).eqSymm
  have δ : Γ ⊢[PRAAx] qmul (radiusPoint one (num 4)) (qadd qone (naturalPoint d)) ≐
      naturalPoint (basisConstant d) := by
    refine (qmul_congr (.eqRefl _) split').eqTrans ?_
    ipra_gauss_eq using [radiusPoint,radiusNumerator,naturalPoint]
  have prime : Γ ⊢[PRAAx] embed (fraction d one) ≐ naturalPoint d :=
    (GaussianEulerDecayOrder.fraction_embedding d one (le_refl one)).eqTrans
      ((GaussianEulerDecayFactorBounds.fraction_is_radius_point d one (le_refl one)).eqTrans
        (by ipra_gauss_eq using [radiusPoint,radiusNumerator,naturalPoint]))
  ipra_gauss_eq with [δ,prime] using [w,G,integralBasis,radiusPoint,radiusNumerator]

/-- Multiplication by the finite sampled quadratic generator satisfies
the integral basis law at arbitrarily advanced native clocks. -/
theorem relation_at (d p D : PTm n) (hd : Γ ⊢[PRAAx] Primes.prime d)
    (class7 : Γ ⊢[PRAAx] rem d (num 8) ≐ num 7) (hD : Γ ⊢[PRAAx] le one D)
    (late : Γ ⊢[PRAAx] le (squareClock d D) p) :
    let w := integralBasis d p
    Γ ⊢[PRAAx] distanceBounded (qmul w w) (qsub w (naturalPoint (basisConstant d))) one (num 4*D) := by
  intro w
  have four : Γ ⊢[PRAAx] le one (num 4) := by ipra_le!
  have err := signed_square_paid d p D hd class7 hD late
  have scaled := bounded_product _ _ one (num 4) one D four hD (radius_bounded one (num 4) four) err
  exact bound_congr (basis_residual d p class7).eqSymm (one_mul _) (.eqRefl _) scaled

#print axioms relation_at

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalVacuumFourierBasisRelation
