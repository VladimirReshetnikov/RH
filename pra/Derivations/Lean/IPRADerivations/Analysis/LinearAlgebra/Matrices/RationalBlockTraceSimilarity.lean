import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalPartialTraceSimilarity
import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalTraceConjugacy
import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalMonicTransport
import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalMatrixScalingLaws

/-! # Similarity invariants for field matrices

A single field-linear change of basis preserves the partial traces
of every power. It also preserves power traces after applying a
monic block polynomial and multiplying by a scalar. Neither the
change of basis nor its inverse has to preserve a lattice. -/

set_option autoImplicit false
set_option maxHeartbeats 1190000
set_option maxRecDepth 23300

namespace LeanProofs.IPRA.Analysis.RationalBlockTrace

open_ipra


open RationalArgmin (subst_rationalEq)
open RationalBlockAlgebraDeterminant (isBlockAlgMat subst_isBlockAlgMat isRatField)
open RationalBlockKrylov (monic monic_intertwine power_block)
open RationalCyclicAction (power subst_power power_intertwine sameTraces subst_sameTraces
  power_trace_at sameTraces_intertwine)
open RationalDivision (rationalEq_trans rationalEq_refl)
open RationalMatrixAlgebra
open RationalMatrixScaling (scaleMat scaleMat_mul_right scaleMat_mul_left scaleMat_congr_matEq)
open RationalMatrixTraceAndProjectors (subst_matTrace)

variable {n : ℕ} {Γ : List (Fm PTm n)} {E u m h A B C V W d U : PTm n}

def blockSimilarity (E u m h A B V W : PTm n) :=
  let r := m*h
  isBlockAlgMat E u m m h V ⋏
    matEq (matMul A V r r r) (matMul V B r r r) r r ⋏
    matEq (matMul V W r r r) (identityMat r) r r ⋏
    matEq (matMul W V r r r) (identityMat r) r r

ipra_subst blockSimilarity [subst_isBlockAlgMat,subst_matEq,subst_matMul,subst_identityMat]

theorem blockSimilarity.power_trace (i : PTm n) (field : Γ ⊢[PRAAx] isRatField E u h)
    (ha : Γ ⊢[PRAAx] isBlockAlgMat E u m m h A) (hb : Γ ⊢[PRAAx] isBlockAlgMat E u m m h B)
    (sim : Γ ⊢[PRAAx] blockSimilarity E u m h A B V W) :
    Γ ⊢[PRAAx] matEq (partialTrace (power A (m*h) i) m h) (partialTrace (power B (m*h) i) m h) h h := by
  ipra_obtain ⟨hv,link,vw,wv⟩ := sim
  exact partialTrace_similar field (power_block i field.andE₁.andE₁ ha)
    (power_block i field.andE₁.andE₁ hb) hv (power_intertwine i link) vw wv

theorem blockSimilarity.monic_traces (c : PTm n) (field : Γ ⊢[PRAAx] isRatField E u h)
    (hc : Γ ⊢[PRAAx] isBlockAlgMat E u d one h C)
    (sim : Γ ⊢[PRAAx] blockSimilarity E u m h A B V W) :
    let r := m*h
    Γ ⊢[PRAAx] sameTraces (scaleMat c (monic A C m h d) r r) (scaleMat c (monic B C m h d) r r) r := by
  ipra_obtain ⟨hv,link,vw,wv⟩ := sim
  have e := matEq_symm (monic_intertwine field.andE₁ hc hv (matEq_symm link))
  refine sameTraces_intertwine ?_ vw wv
  exact matEq_trans (scaleMat_mul_right _ _ _ _ _ _)
    (matEq_trans (scaleMat_congr_matEq (rationalEq_refl _) e) (matEq_symm (scaleMat_mul_left _ _ _ _ _ _)))

theorem sameTraces_trans (x : Γ ⊢[PRAAx] sameTraces U A m) (y : Γ ⊢[PRAAx] sameTraces A B m) :
    Γ ⊢[PRAAx] sameTraces U B m := by
  unfold sameTraces
  ipra_enter [hi] with [x,y] using [subst_sameTraces,subst_rationalEq,subst_matTrace,subst_power]
  exact rationalEq_trans (power_trace_at x hi) (power_trace_at y hi)

#print axioms blockSimilarity.power_trace
#print axioms blockSimilarity.monic_traces
#print axioms sameTraces_trans

end LeanProofs.IPRA.Analysis.RationalBlockTrace
