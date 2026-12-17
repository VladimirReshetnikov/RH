import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalTracePlaneCoordinates

/-! # Realize the weighted chart equation in the frame dimensions -/

set_option autoImplicit false
set_option maxHeartbeats 1250000
set_option maxRecDepth 17000

namespace LeanProofs.IPRA.Analysis.RationalIntegralPlane

open_ipra
open GaussianRationalSyntheticBounds (natCode)
open RationalBlockMatrices (blockDiagMat subst_blockDiagMat subst_vcatMat)
open RationalLiftChainExchange (metricGram_congr_matEq)
open RationalLocalInversion (scaleMat)
open RationalMatrixAlgebra
open RationalMatrixTraceAndProjectors (metricGram subst_metricGram)
open RationalMetricGraph (Coordinates)
open RationalMetricGraph.Coordinates (model)
open RationalStarAlgebraTraceForm (blockMetric subst_blockMetric traceForm subst_traceForm)
open RationalSymmetricFactorization (symmetric)

variable {n : ℕ} {Γ : List (Fm PTm n)} {T P N h g u t : PTm n}

private theorem reindex {C A H G r p q b a w : PTm n}
    (rank : Γ ⊢[PRAAx] g ≐ a) (positive : Γ ⊢[PRAAx] p ≐ q)
    (width : Γ ⊢[PRAAx] p+h ≐ b) (blocks : Γ ⊢[PRAAx] u ≐ w)
    (gram : Γ ⊢[PRAAx] matEq (metricGram (model (blockMetric T a h) C q h r)
      (blockDiagMat A H b (r+r)) (b+(r+r)) (b+(r+r))) (traceForm T G w h) (b+(r+r)) (b+(r+r))) :
    Γ ⊢[PRAAx] matEq (metricGram (model (blockMetric T g h) C p h r)
      (blockDiagMat A H (p+h) (r+r)) (p+h+(r+r)) (p+h+(r+r)))
      (traceForm T G u h) (p+h+(r+r)) (p+h+(r+r)) := by
  ipra_rw [width,positive,rank,blocks] using
    [subst_matEq,subst_metricGram,model,subst_blockMetric,subst_traceForm,subst_blockDiagMat]
  exact gram

private theorem through_rows {A D W p d : PTm n} (size : Γ ⊢[PRAAx] d ≐ p+h+(t*h+t*h))
    (gram : Γ ⊢[PRAAx] matEq (metricGram D
      (blockDiagMat A (blockDiagMat (blockMetric T t h) (identityMat (t*h)) (t*h) (t*h))
        (p+h) (t*h+t*h)) (p+h+(t*h+t*h)) (p+h+(t*h+t*h))) W (p+h+(t*h+t*h)) (p+h+(t*h+t*h))) :
    let x := (rows A p h (t*h)).weighted T t h d
    Γ ⊢[PRAAx] matEq (metricGram D (x.chart p h d (t*h)) (p+h+(t*h+t*h)) d) W d d := by
  dsimp only [Coordinates.chart,Coordinates.weighted]
  ipra_rw [size] using [subst_matEq,subst_metricGram,subst_vcatMat,subst_matMul]
  exact matEq_trans (metricGram_congr_matEq (matEq_refl _ _ _) (weighted_rows A T p t h)) gram

def coordinates (P N g t h : PTm n) :=
  rows (middleChange P N (monus g one*h) h) (g*h) h (t*h)

theorem lattice_chart (pos : Γ ⊢[PRAAx] le one g) (size : Γ ⊢[PRAAx] u ≐ g+one+(t+t))
    (st : Γ ⊢[PRAAx] symmetric T h) (hn : Γ ⊢[PRAAx] le one N)
    (norm : Γ ⊢[PRAAx] matEq (metricGram T P h h) (scaleMat (natCode N) T h h) h h) :
    let x := (coordinates P N g t h).weighted T t h (u*h)
    let D := model (blockMetric T g h) (scaleMat (natCode N) T h h) (g*h) h (t*h)
    Γ ⊢[PRAAx] matEq (metricGram D (x.chart (g*h) h (u*h) (t*h))
      (g*h+h+(t*h+t*h)) (u*h)) (traceForm T (lattice N g t h) u h) (u*h) (u*h) := by
  intro x D
  let s := monus g one
  have rank : Γ ⊢[PRAAx] g ≐ s+one := (eq_add_of_le pos).eqTrans (add_comm _ _)
  have dim : Γ ⊢[PRAAx] u*h ≐ g*h+h+(t*h+t*h) := by ipra_rw [size]; ipra_ring
  have k : Γ ⊢[PRAAx] g*h ≐ s*h+h := (congrMul rank (.eqRefl h)).eqTrans (by ipra_ring)
  have width := (congrAdd k (.eqRefl h)).eqTrans (add_assoc _ _ _)
  have blocks : Γ ⊢[PRAAx] u ≐ s+(one+one)+(t+t) :=
    size.eqTrans ((congrAdd (congrAdd rank (.eqRefl _)) (.eqRefl _)).eqTrans (by ipra_ring))
  exact through_rows dim (reindex rank k width blocks (ambient_gram s t st hn norm))

#print axioms lattice_chart

end LeanProofs.IPRA.Analysis.RationalIntegralPlane
