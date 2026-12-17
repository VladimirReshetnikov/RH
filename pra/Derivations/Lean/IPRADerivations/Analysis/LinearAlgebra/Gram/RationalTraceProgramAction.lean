import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalTraceCalibration
import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalTraceBorderPositive
import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalTraceMixedEntry
import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalLiftChainExchange

/-! # Recover both metrics and the motion of a trace action -/

set_option autoImplicit false
set_option maxHeartbeats 2200000
set_option maxRecDepth 21000

namespace LeanProofs.IPRA.Analysis.PairedDiscriminants

open_ipra
open RationalLiftChainExchange (metricGram_congr_matEq)
open RationalOrthogonalBasis (symmetric_congr_matEq positivePivots_congr_matEq)
open RationalBlockAlgebraDeterminant (isRatField isBlockAlgMat)
open RationalDeterminantPrimeIntegral (integerMatrix)
open RationalIntegralBlocks (integerBasis integer_basis_trace)
open RationalMatrixAlgebra
open RationalMatrixTraceAndProjectors (metricGram subst_metricGram)
open RationalMetricGraph
open RationalStarAlgebraTraceForm (basisTraceGram basisTraceGram_symmetric isStarAlg traceForm)
open RationalSymmetricFactorization (symmetric positivePivots symmetric_positive_nonzero
  subst_positivePivots)

namespace TraceProgram

variable {n : ℕ} {Γ : List (Fm PTm n)} {p : TraceProgram n} {h N U V : PTm n}

def metric (p : TraceProgram n) (N h : PTm n) :=
  TracePair.bordered (basisTraceGram p.E p.C h) N p.g h

def target (p : TraceProgram n) (N h : PTm n) :=
  let s := p.moving p.U N h
  traceForm (s.trace h) s.G s.v h

def fieldData (p : TraceProgram n) (h : PTm n) :=
  isRatField p.E p.a h ⋏ isStarAlg p.E p.a p.C h ⋏ integerBasis p.E h ⋏
  integerMatrix p.C h ⋏ positivePivots (basisTraceGram p.E p.C h) h

def action (p : TraceProgram n) (N h U : PTm n) :=
  let b := (p.g+one)*h
  let H := p.metric N h
  isBlockAlgMat p.E p.a (p.g+one) (p.g+one) h U ⋏ matEq (metricGram H U b b) H b b

theorem metrics (hN : Γ ⊢[PRAAx] le one N) (field : Γ ⊢[PRAAx] p.fieldData h) :
    let b := (p.g+one)*h
    let H := p.metric N h
    let P := p.target N h
    Γ ⊢[PRAAx] symmetric H b ⋏ positivePivots H b ⋏ symmetric P b ⋏ positivePivots P b := by
  intro b H P
  have st := basisTraceGram_symmetric _ _ _ _ field.andE₂.andE₁
  have sh := trace_border_symmetric N p.g st
  have ph := trace_border_positive p.g hN st field.andE₂.andE₂.andE₂.andE₂
  have dim : Γ ⊢[PRAAx] b ≐ p.g*h+h := by unfold b; ipra_ring
  have pos : Γ ⊢[PRAAx] positivePivots H b := by
    ipra_rw [dim] using [subst_positivePivots]
    exact ph
  have eq := trace_border (Γ := Γ) (basisTraceGram p.E p.C h) N p.g h
  exact .andI sh (.andI pos (.andI (symmetric_congr_matEq eq sh)
    (positivePivots_congr_matEq eq pos)))

theorem of_action (hN : Γ ⊢[PRAAx] le one N) (field : Γ ⊢[PRAAx] p.fieldData h)
    (act : Γ ⊢[PRAAx] p.action N h U) :
    let b := (p.g+one)*h
    let H := p.metric N h
    let s := p.moving U N h
    let d := p.g*h
    Γ ⊢[PRAAx] s.regular H h ⋏
      s.motion H h N U (inclusion d h) (inverseLast U d h) (reader d h) ⋏
      matEq (metricGram (p.target N h) U b b) H b b := by
  intro b H s d
  unfold fieldData at field
  ipra_rcases field as ⟨alg,star,basis,ic,pos⟩
  have nz := symmetric_positive_nonzero _ _ (basisTraceGram_symmetric _ _ _ _ star) pos
  have dim : Γ ⊢[PRAAx] b ≐ d+h := by unfold b d; ipra_ring
  have iso : Γ ⊢[PRAAx] matEq (metricGram H U b b) H b b := act.andE₂
  have raw := iso
  ipra_rw [dim] at raw using [subst_matEq,subst_metricGram]
  have data := TracePair.moving_pair hN alg star nz (integer_basis_trace star ic basis) act.andE₁ raw
  have eq := trace_border (Γ := Γ) (basisTraceGram p.E p.C h) N p.g h
  exact .andI data.andE₁ (.andI data.andE₂.andE₂
    (matEq_trans (metricGram_congr_matEq (matEq_symm eq) (matEq_refl U b b)) iso))

#print axioms metrics
#print axioms of_action

end TraceProgram

end LeanProofs.IPRA.Analysis.PairedDiscriminants
