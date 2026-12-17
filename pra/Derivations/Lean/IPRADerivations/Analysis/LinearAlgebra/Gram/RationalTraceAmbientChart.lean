import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalTraceHyperChart
import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalTraceMiddleChart

/-! # The ambient chart of the integral plane lattice

The positive and negative coordinates use the triangular plane
change. The hyperbolic pairs use the repeated trace on the first
half only. The result is the trace of the integral ambient matrix.
-/

set_option autoImplicit false
set_option maxHeartbeats 900000

namespace LeanProofs.IPRA.Analysis.RationalIntegralPlane

open_ipra
open GaussianRationalSyntheticBounds (natCode)
open RationalBlockMatrices (blockDiagMat subst_blockDiagMat)
open RationalBlockTriangular (matEq_blockDiagMat matNeg)
open RationalLocalInversion (scaleMat)
open RationalMatrixAlgebra
open RationalMatrixTraceAndProjectors (metricGram subst_metricGram)
open RationalMetricGraph (trace_direct_sum)
open RationalMetricGraph.Coordinates (hyper model)
open RationalStarAlgebraTraceForm (blockMetric traceForm subst_traceForm)
open RationalSymmetricFactorization (symmetric)

variable {n : ℕ} {Γ : List (Fm PTm n)} {T P N h : PTm n}

def ambientChange (T P N s t h : PTm n) :=
  let k := s*h
  let r := t*h
  blockDiagMat (middleChange P N k h)
    (blockDiagMat (blockMetric T t h) (identityMat r) r r) (k+(h+h)) (r+r)

theorem ambient_trace (T N s t h : PTm n) :
    let k := s*h
    let r := t*h
    let b := k+(h+h)
    let u := s+(one+one)+(t+t)
    Γ ⊢[PRAAx] matEq (traceForm T (ambient N k h r) u h)
      (blockDiagMat (traceForm T (middle N k h) (s+(one+one)) h)
        (traceForm T (hyper r) (t+t) h) b (r+r)) (b+(r+r)) (b+(r+r)) := by
  intro k r b u
  have tr := trace_direct_sum (Γ := Γ) T (middle N k h) (hyper r) (s+(one+one)) (t+t) h
  have width : Γ ⊢[PRAAx] (s+(one+one))*h ≐ s*h+(h+h) := by ipra_ring
  have pairs : Γ ⊢[PRAAx] (t+t)*h ≐ t*h+t*h := by ipra_ring
  ipra_rw [width,pairs] at tr using [subst_matEq,subst_traceForm,subst_blockDiagMat]
  exact tr

private theorem resize {A B p q v d Y X : PTm n} (size : Γ ⊢[PRAAx] p ≐ q)
    (gram : Γ ⊢[PRAAx] matEq (metricGram (blockDiagMat A B q v) X d d) Y d d) :
    Γ ⊢[PRAAx] matEq (metricGram (blockDiagMat A B p v) X d d) Y d d := by
  ipra_rw [size] using [subst_matEq,subst_metricGram,subst_blockDiagMat]
  exact gram

theorem ambient_gram (s t : PTm n) (st : Γ ⊢[PRAAx] symmetric T h)
    (hn : Γ ⊢[PRAAx] le one N)
    (norm : Γ ⊢[PRAAx] matEq (metricGram T P h h) (scaleMat (natCode N) T h h) h h) :
    let k := s*h
    let r := t*h
    let d := k+(h+h)+(r+r)
    let u := s+(one+one)+(t+t)
    let D := model (blockMetric T (s+one) h) (scaleMat (natCode N) T h h) (k+h) h r
    Γ ⊢[PRAAx] matEq (metricGram D (ambientChange T P N s t h) d d)
      (traceForm T (ambient N k h r) u h) d d := by
  intro k r d u D
  let A := blockDiagMat (blockMetric T (s+one) h) (matNeg (scaleMat (natCode N) T h h) h h) (k+h) h
  let V := blockDiagMat (blockMetric T t h) (identityMat r) r r
  have split := gram_sum (Γ := Γ) A (hyper r) (middleChange P N k h) V (k+(h+h)) (r+r)
  have both := matEq_blockDiagMat (middle_gram s hn norm) (hyper_trace t st)
  have result := matEq_trans split (matEq_trans both (matEq_symm (ambient_trace T N s t h)))
  exact resize (add_assoc k h h) result

#print axioms ambient_trace
#print axioms ambient_gram

end LeanProofs.IPRA.Analysis.RationalIntegralPlane
