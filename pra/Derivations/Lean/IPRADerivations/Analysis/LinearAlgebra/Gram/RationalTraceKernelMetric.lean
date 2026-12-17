import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalTraceKernelChart
import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalMovingPair

/-! # The metric of the integral coordinates on the kernel

On the retained space the last positive summand has multiplier N.
The appended zero row makes the last ambient metric irrelevant. -/

set_option autoImplicit false
set_option maxHeartbeats 1000000

namespace LeanProofs.IPRA.Analysis.RationalIntegralPlane

open_ipra
open GaussianRationalSyntheticBounds (natCode)
open RationalBlockMatrices (blockDiagMat vcatMat)
open RationalBlockTriangular (zeroMat matMul_zero_right matMul_hcat_vcat matAdd_zero_right
  matAdd_congr_matEq transpose_vcatMat matEq_blockDiagMat)
open RationalBorderScale (border)
open RationalLiftChainExchange (metricGram_congr_matEq metricGram_id_basis)
open RationalLocalInversion (scaleMat)
open RationalLocalLattice (matMul_hcat_blockDiag)
open RationalMatrixAlgebra
open RationalMatrixTraceAndProjectors (metricGram subst_metricGram)
open RationalMetricGraph (trace_split trace_border)
open RationalStarAlgebraTraceForm (blockMetric subst_blockMetric traceForm subst_traceForm)
open PairedDiscriminants.TracePair (bordered)

variable {n : ℕ} {Γ : List (Fm PTm n)} {T P N h g : PTm n}

theorem gram_append_zero (A B X p q m : PTm n) :
    Γ ⊢[PRAAx] matEq (metricGram (blockDiagMat A B p q)
      (vcatMat X (zeroMat q m) p q m) (p+q) m) (metricGram A X p m) m m := by
  have row := matEq_trans (matMul_congr_left (Γ := Γ) (blockDiagMat A B p q) m (p+q) (p+q)
    (transpose_vcatMat X (zeroMat q m) p q m)) (matMul_hcat_blockDiag _ _ A B m p q)
  refine matEq_trans (matMul_congr_left _ _ _ _ row) (matEq_trans (matMul_hcat_vcat _ _ _ _ m p q m) ?_)
  exact matEq_trans (matAdd_congr_matEq (matEq_refl _ m m) (matMul_zero_right m q m _))
    (matAdd_zero_right _ m m)

def retainedForm (N k h : PTm n) := blockDiagMat (identityMat k) (border N h) k h

ipra_subst retainedForm [RationalBlockMatrices.subst_blockDiagMat,subst_identityMat,
  RationalBorderScale.subst_border]

theorem last_similarity (s : PTm n)
    (norm : Γ ⊢[PRAAx] matEq (metricGram T P h h) (scaleMat (natCode N) T h h) h h) :
    let k := s*h
    Γ ⊢[PRAAx] matEq (metricGram (blockMetric T (s+one) h)
      (blockDiagMat (identityMat k) P k h) (k+h) (k+h))
      (traceForm T (retainedForm N k h) (s+one) h) (k+h) (k+h) := by
  intro k
  let J := blockMetric T s h
  have dim : Γ ⊢[PRAAx] (s+one)*h ≐ k+h := by unfold k; ipra_ring
  have tr := RationalLocalJacobi.matEq_dim_congr dim dim (trace_border (Γ := Γ) T N s h)
  refine matEq_trans (metricGram_congr_matEq (trace_split T s h) (matEq_refl _ _ _)) ?_
  exact matEq_trans (gram_sum J T _ P k h)
    (matEq_trans (matEq_blockDiagMat (metricGram_id_basis J k) norm) tr)

theorem include_metric (rank : Γ ⊢[PRAAx] le one g)
    (norm : Γ ⊢[PRAAx] matEq (metricGram T P h h) (scaleMat (natCode N) T h h) h h) :
    let k := monus g one*h
    Γ ⊢[PRAAx] matEq (metricGram (bordered T N g h) (includePositive P k h) ((g+one)*h) (g*h))
      (traceForm T (retainedForm N k h) g h) (g*h) (g*h) := by
  intro k
  let s := monus g one
  have eq : Γ ⊢[PRAAx] g ≐ s+one := (eq_add_of_le rank).eqTrans (add_comm _ _)
  have pos : Γ ⊢[PRAAx] g*h ≐ k+h := (congrMul eq (.eqRefl h)).eqTrans (by unfold k s; ipra_ring)
  have dim : Γ ⊢[PRAAx] (g+one)*h ≐ g*h+h := by ipra_ring
  unfold bordered
  ipra_rw [dim,pos,eq] using [subst_matEq,subst_metricGram,subst_blockMetric,subst_traceForm,
    RationalBlockMatrices.subst_blockDiagMat]
  exact matEq_trans (gram_append_zero _ _ _ (k+h) h (k+h)) (last_similarity s norm)

#print axioms gram_append_zero
#print axioms include_metric

end LeanProofs.IPRA.Analysis.RationalIntegralPlane
