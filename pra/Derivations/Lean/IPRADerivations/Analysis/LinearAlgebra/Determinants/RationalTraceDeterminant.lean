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
open GaussianRationalMatrixFiniteSums (matrixProduct subst_matrixProduct)
open GaussianRationalMatrixTrace (trace subst_trace)
open GaussianScalarIdentityDeterminant (identityTable subst_identityTable)
open RationalArgmin (rationalEq subst_rationalEq)
open RationalGaussianEmbedding (embed subst_embed embed_equal)
open RationalMatrixAlgebra
open RationalMatrixTraceAndProjectors (diagSumBody matTrace subst_matTrace)
open RationalRowSpanGaussianEmbedding (matrix subst_matrix)
open RationalScalarDeterminantGaussianEmbedding (determinant determinant_equality_iff)

variable {n : ℕ} {Γ : List (Fm PTm n)} {A B T U m : PTm n}

namespace RationalGaussianProduct


private theorem of_table {A m k x : PTm n} {f : PTm 3}
    (h : Γ ⊢[PRAAx] matrix A m k ≐ Foundations.Table.table f m k x) :
    Γ ⊢[PRAAx] embeds A (Foundations.Table.table f m k x) m k :=
  (embeds_iff _ _ _ _).iffMp (h.eqTrans (Foundations.Table.coordinate_of_table _ _ _ _).eqSymm)

theorem standard (A m k : PTm n) : Γ ⊢[PRAAx] embeds A (matrix A m k) m k :=
  of_table (.eqRefl _)

theorem unit (m : PTm n) : Γ ⊢[PRAAx] embeds (identityMat m) (identityTable m) m m :=
  of_table (matrix_identityMat m)

theorem square_product (ha : Γ ⊢[PRAAx] embeds A T m m) (hb : Γ ⊢[PRAAx] embeds B U m m) :
    Γ ⊢[PRAAx] embeds (matMul A B m m m) (matrixProduct T U m) m m :=
  of_table ((product_code ha hb).eqTrans (GaussianRightMapCode.right_map_square T U m))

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
