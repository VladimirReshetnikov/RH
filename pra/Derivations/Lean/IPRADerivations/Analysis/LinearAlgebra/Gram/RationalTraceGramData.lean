import IPRADerivations.Analysis.LinearAlgebra.Gram.QuadraticTraceMetric
import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalRegularGramEquality

/-! # Recover the full Gram data of frames over a trace order -/

set_option autoImplicit false
set_option maxHeartbeats 1850000
set_option maxRecDepth 35000

namespace LeanProofs.IPRA.Analysis.RationalMetricGraph.TraceOrder

open_ipra
open RationalBlockAlgebraDeterminant (isBlockAlgMat)
open RationalMatrixAlgebra (matEq subst_matEq)
open RationalProjectedEnergy (equalBlocks equalGramData regular_gram gram_data_iff)
open RationalStarAlgebraTraceForm (basisTraceGram isStarAlg subst_isStarAlg stdCol subst_stdCol)
open RationalSymmetricFactorization (symmetric_positive_nonzero)

variable {n : ℕ} {Γ : List (Fm PTm n)}

theorem gram_blocks_iff (A : TraceOrder n) (Y V : PTm 2) (U h x i j : PTm n)
    (data : Γ ⊢[PRAAx] A.valid) (dim : Γ ⊢[PRAAx] A.dim ≐ h)
    (unit : Γ ⊢[PRAAx] matEq A.a (stdCol A.dim zero) A.dim one)
    (l : Γ ⊢[PRAAx] isBlockAlgMat A.E A.a U U h (inst2 Y i x))
    (r : Γ ⊢[PRAAx] isBlockAlgMat A.E A.a U U h (inst2 Y j x)) :
    let H := basisTraceGram A.E A.C h
    Γ ⊢[PRAAx] Fm.iff (equalBlocks Y V H U h x i j) (equalGramData Y V H U h x i j) := by
  have star : Γ ⊢[PRAAx] isStarAlg A.E A.a A.C h := by
    ipra_rw [←dim] using [subst_isStarAlg]
    exact data.andE₂.andE₁
  have dual := A.unit_dual h data dim
  have det := symmetric_positive_nonzero _ _ dual.andE₁ dual.andE₂.andE₁
  ipra_rw [dim] at unit using [subst_matEq,subst_stdCol]
  exact gram_data_iff Y V A.E A.a _ U h x i j (le_congr (.eqRefl _) dim data.andE₁)
    unit (regular_gram star det l) (regular_gram star det r)

#print axioms gram_blocks_iff

end LeanProofs.IPRA.Analysis.RationalMetricGraph.TraceOrder
