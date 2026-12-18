import IPRADerivations.Analysis.Polynomials.CompanionMatrices.GaussianCharacteristicTraceDeterminant
import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalGaussianProduct
import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalCyclicAction

/-! # Determinant transfer from rational traces of positive powers

For two rational matrices of dimension m, it suffices to compare the
traces of powers 1 through m. The proof transports the Gaussian rational
coefficient recurrence through the entrywise embedding. No change of
basis or invertibility assumption is needed. -/

set_option autoImplicit false
set_option maxHeartbeats 850000
set_option maxRecDepth 19000

namespace LeanProofs.IPRA.Analysis

open_ipra
open GaussianRationalMatrixFiniteSums (matrixProduct subst_matrixProduct product_lookup)
open GaussianRationalMatrixTrace (trace subst_trace)
open GaussianRationalRightMapRank (right_map_cell)
open GaussianScalarIdentityDeterminant (identityTable subst_identityTable identity_lookup)
open RationalArgmin (rationalEq subst_rationalEq)
open RationalGaussianEmbedding (embed subst_embed embed_equal)
open RationalMatrixAlgebra
open RationalMatrixTraceAndProjectors (diagSumBody matTrace subst_matTrace)
open RationalRowSpanGaussianEmbedding (matrix matrix_lookup subst_matrix)
open RationalScalarDeterminantGaussianEmbedding (determinant determinant_equality_iff)

variable {n : ℕ} {Γ : List (Fm PTm n)} {A B T U m : PTm n}

namespace RationalGaussianProduct

open private identity_entry from IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalFullRows

theorem standard (A m k : PTm n) : Γ ⊢[PRAAx] embeds A (matrix A m k) m k := by
  unfold embeds embedRow
  ipra_enter [hi,hj] using [subst_matrix]
  exact (matrix_lookup _ _ _ _ _ hi hj).eqSymm

theorem unit (m : PTm n) : Γ ⊢[PRAAx] embeds (identityMat m) (identityTable m) m m := by
  unfold embeds embedRow
  ipra_enter [hi,hj] using [subst_identityMat,subst_identityTable]
  exact (identity_entry hi hj).eqTrans (identity_lookup _ _ _ hi hj).eqSymm

theorem square_product (ha : Γ ⊢[PRAAx] embeds A T m m) (hb : Γ ⊢[PRAAx] embeds B U m m) :
    Γ ⊢[PRAAx] embeds (matMul A B m m m) (matrixProduct T U m) m m := by
  unfold embeds embedRow
  ipra_enter [hi,hj] with [ha,hb] using [subst_matMul,subst_matrixProduct]
  exact (product_cell ha hb hi hj).eqTrans
    ((right_map_cell _ _ _ _ _ _ _ hi hj).eqTrans (product_lookup _ _ _ _ _ hi hj).eqSymm)

theorem powers (j : PTm n) (ha : Γ ⊢[PRAAx] embeds A T m m) :
    Γ ⊢[PRAAx] embeds (RationalCyclicAction.power A m j)
      (GaussianCharacteristicVariation.power T m j) m m := by
  ipra_binduct j using [subst_embeds,RationalCyclicAction.subst_power,GaussianCharacteristicVariation.subst_power]
  · ipra_rw [RationalCyclicAction.power_zero,GaussianCharacteristicVariation.power_zero] using [subst_embeds]
    exact unit _
  · ipra_step [ih] with [ha] using [subst_embeds,RationalCyclicAction.subst_power,
      GaussianCharacteristicVariation.subst_power]
    ipra_rw [RationalCyclicAction.power_succ,GaussianCharacteristicVariation.power_succ] using [subst_embeds]
    exact square_product ha ih

theorem trace_embedding (h : Γ ⊢[PRAAx] embeds A T m m) :
    Γ ⊢[PRAAx] embed (matTrace A m) ≐ trace T m := by
  refine (RationalGaussianRealPart.embed_sum diagSumBody m A).eqTrans ?_
  ipra_qsum_congr [hi] with [h] using [trace,subst_embeds]
  simpa [RationalGaussianRealPart.embedBody,diagSumBody,inst2] using at_cell h hi hi

end RationalGaussianProduct

namespace RationalCyclicAction

def sameTraces (A B m : PTm n) := Fm.all (lt (var 0) (Syn.shift m) ⟶
  rationalEq (matTrace (power (Syn.shift A) (Syn.shift m) (succ (var 0))) (Syn.shift m))
    (matTrace (power (Syn.shift B) (Syn.shift m) (succ (var 0))) (Syn.shift m)))
ipra_subst sameTraces [Syn.subst_shift,Syn.shift_subst,subst_rationalEq,subst_matTrace,subst_power]

theorem power_trace_at {j : PTm n} (h : Γ ⊢[PRAAx] sameTraces A B m) (hj : Γ ⊢[PRAAx] lt j m) :
    Γ ⊢[PRAAx] rationalEq (matTrace (power A m (succ j)) m) (matTrace (power B m (succ j)) m) := by
  unfold sameTraces at h
  ipra_specialize h at j as e with [hj] using [subst_rationalEq,subst_matTrace,subst_power]
  exact e

theorem embedded_traces (h : Γ ⊢[PRAAx] sameTraces A B m) :
    Γ ⊢[PRAAx] GaussianCharacteristicVariation.sameTraces (matrix A m m) (matrix B m m) m := by
  unfold GaussianCharacteristicVariation.sameTraces
  ipra_enter [hj] with [h] using [subst_sameTraces,subst_matrix,subst_trace,GaussianCharacteristicVariation.subst_power]
  ipra_scope j sh Δ shifting [A,B,m]
  have f (X : PTm (n+1)) := RationalGaussianProduct.trace_embedding
    (RationalGaussianProduct.powers (Γ := Δ) (succ j) (RationalGaussianProduct.standard X m' m'))
  exact (f A').eqSymm.eqTrans ((embed_equal _ _ (power_trace_at h hj)).eqTrans (f B'))

theorem determinant_of_traces (h : Γ ⊢[PRAAx] sameTraces A B m) :
    Γ ⊢[PRAAx] rationalEq (determinant A m) (determinant B m) :=
  (determinant_equality_iff _ _ _ _).iffMpr
    (GaussianCharacteristicVariation.determinant_of_traces (embedded_traces h))

#print axioms RationalGaussianProduct.powers
#print axioms RationalGaussianProduct.trace_embedding
#print axioms embedded_traces
#print axioms determinant_of_traces

end RationalCyclicAction
end LeanProofs.IPRA.Analysis
