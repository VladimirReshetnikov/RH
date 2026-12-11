import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TwistThetaOrdinaryReportVertex
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TwistThetaEulerObservation
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TwistAuditTransfer

/-! The principal character of the base level contributes a Legendre
column with local Euler factors removed. Compare its primitive sample
at the clock of this correction, before passing to the larger table. -/

set_option autoImplicit false

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TwistThetaPrincipalEulerTarget

open_ipra
open LeanProofs.IPRA.Analysis
open ChangedLevelNamedEulerQuotient (correctionF)
open ChangedLevelTaylorPrimeVertex (taylorF)
open GaussianCoefficientNameBounds (unit)
open GaussianExponentialReference (unit_monotone)
open GaussianFastValueCut (exponent)
open GaussianNameArithmetic (multiplyModulus)
open GaussianRationalDistanceOrder (distance_congr)
open GaussianRationalHorner (evaluate)
open GaussianRationalMetric (bounded)
open GeneratedExponentTables (count indexOfRaw)
open PrimeRemainderLegendrePacket (legendreRaw)
open QuadraticRightBoxGrid (centeredVertex)
open TwistAuditTransfer (passRow)
open TwistChoiceCount (gammaExponent)
open TwistThetaEulerObservation (clock clock_margin primitiveObservation correctionObservation principal_euler_observations)
open TwistThetaFixedMargin (marginAtWidth)
open TwistThetaGammaStripChart (factorHeight)
open TwistThetaOrdinaryCompletedProduct (completed_product_at_target)
open TwistThetaOrdinaryLiteralTargetMargin (prefix_error_at)
open TwistThetaOrdinaryPrefixMargin (prefixErrorDen literal_table_after_prefix)
open TwistThetaOrdinaryReportVertex (offsetNumerator targetDenominator ordinateNumerator evaluator_at_vertex)
open TwistThetaOrdinaryStoredResidual (storedResidual)
open TwistThetaOrdinaryUniformRight (uniformSchedule storedPolynomials)
open TwistThetaRightGammaUniformWindow (factorCap)
open TwistThetaStripBoundaryInputs (boundaryRadius)
open TwistThetaStripExponentCoordinates (node)
open TwistThetaTableMargin (tableErrorDen)

variable {n : ℕ} {Γ : List (Fm PTm n)}

/-- The change of level already pays the original Legendre prefix. -/
theorem later (q W h A : PTm n) (hq : Γ ⊢[PRAAx] le one q) :
    Γ ⊢[PRAAx] le (tableErrorDen one (q*W) h) (unit (exponent A (clock q W h))) := by
  have cost : Γ ⊢[PRAAx] le (tableErrorDen one (q*W) h) (tableErrorDen q W h) := by
    unfold tableErrorDen
    exact Common.mul_le_mul
      (le_congr (by ipra_ring) (.eqRefl _) (le_refl _))
      (pw_le_pw_exp Common.one_le_two (mul_le_mul_left two hq))
  have big := le_trans (by ipra_le! : Γ ⊢[PRAAx] le (tableErrorDen q W h) (num 3*tableErrorDen q W h))
    (clock_margin q W h)
  exact le_trans cost (le_trans big (unit_monotone (le_add_right _ _)))

set_option maxHeartbeats 900000 in
/-- Once the ordinary residual and mollifier estimates hold, the
augmented principal row passes at the full base modulus q. -/
theorem principal_at_vertex (q d W k z Y J H S i j ks : PTm n)
    (hq : Γ ⊢[PRAAx] le one q) (prime : Γ ⊢[PRAAx] Primes.prime (succ d))
    (odd : Γ ⊢[PRAAx] par (succ d) ≐ one)
    (hX : Γ ⊢[PRAAx] le (num 768) (q*W)) (hk : Γ ⊢[PRAAx] le (num 16) k)
    (height : Γ ⊢[PRAAx] le (two*(k+one)*(num 12+num 9*H)) (q*W))
    (size : Γ ⊢[PRAAx] le (succ d) (pw (q*W) (two*k)))
    (cap : Γ ⊢[PRAAx] le (factorCap H) (q*W)) (wide : Γ ⊢[PRAAx] le H Y)
    (threshold : Γ ⊢[PRAAx] le (num 100*pw two (two*gammaExponent (factorHeight H))) ((q*W)*(q*W)))
    (hS : Γ ⊢[PRAAx] le one S) (left : Γ ⊢[PRAAx] le S (two*i)) (right : Γ ⊢[PRAAx] le i (two*S))
    (hj : Γ ⊢[PRAAx] le j (two*(S*H))) (hH : Γ ⊢[PRAAx] le H (J+num 8))
    (stage : Γ ⊢[PRAAx] le (RetainedTaylorEvaluationName.clock (clock q W (factorHeight H))) (succ ks)) :
    let X := q*W
    let t := pw X k
    let C := X*X+num 3
    let x := node (offsetNumerator S i) (ordinateNumerator S H j) (targetDenominator S)
    (Γ ⊢[PRAAx] bounded (evaluate (storedPolynomials d t z Y C).2 x) C one) →
    (Γ ⊢[PRAAx] bounded (evaluate (storedResidual d t z Y C) x)
      (num 4*succ (boundaryRadius (num 33) (num 26))) (pw two (num 20)*(X*X))) →
    (Γ ⊢[PRAAx] passRow q (succ d) J ks (centeredVertex J S H i j)
      (marginAtWidth q W (factorHeight H)) (count q)) := by
  intro X t C x mollifier residual
  let P := succ d
  let b := indexOfRaw P (legendreRaw P)
  let h := factorHeight H
  let A := offsetNumerator S i
  let D := targetDenominator S
  let B := ordinateNumerator S H j
  let data := ChangedLevelTaylorPrimeVertex.data P b J S H i j
  let corr := ChangedLevelTaylorQuotient.correctionData P (q*P) b S H i j
  let cost := multiplyModulus taylorF correctionF data corr
  let r := exponent cost (clock q W h)
  ipra_rcases evaluator_at_vertex d J S H i j prime odd hS left right hj hH as ⟨point,hD,hA,hB,inputs⟩
  have hX₂ : Γ ⊢[PRAAx] le two X := le_trans (by ipra_le!) hX
  have scale : Γ ⊢[PRAAx] le (X*X*(X*X)) t := by
    have e : Γ ⊢[PRAAx] pw X (num 4) ≐ X*X*(X*X) := by ipra_pow_eq
    exact le_congr e (.eqRefl _) (pw_le_pw_exp (le_trans Common.one_le_two hX₂) (le_trans (by ipra_le!) hk))
  have product := completed_product_at_target d X t z Y H A D B prime hX₂ scale cap hD wide hA hB mollifier residual
  have approximation := prefix_error_at d X k z Y H A D J r B prime odd hX hk height size threshold hD
    (later q W h cost hq) inputs
  have e : Γ ⊢[PRAAx] prefixErrorDen one X h ≐ prefixErrorDen q W h := by
    unfold prefixErrorDen
    unfold X
    ipra_ring
  have move := congrAp2 taylorF (Prf.eqRefl r)
    (Common.congrPairT (.eqRefl (pairT P b)) (Common.congrPairT (.eqRefl J) point))
  have near := distance_congr (.eqRefl _) move (.eqRefl _) e approximation
  have factors := principal_euler_observations q P W h J J S H i j ks hq prime odd hS left
    (le_trans right (by ipra_le!)) hj hH hH stage
  exact literal_table_after_prefix _ _ (primitiveObservation q W h P (q*P) b J S H i j) _
    (correctionObservation q W h P (q*P) b J S H i j) _ q W h threshold product.andE₁ mollifier
    product.andE₂ near factors.andE₁ factors.andE₂

#print axioms later
#print axioms principal_at_vertex

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TwistThetaPrincipalEulerTarget
