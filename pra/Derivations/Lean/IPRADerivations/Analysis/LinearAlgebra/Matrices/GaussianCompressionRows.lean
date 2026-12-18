import IPRADerivations.Analysis.LinearAlgebra.Matrices.GaussianCompressionErrors

/-! # Comparing compressions across ambient representations

A change of ambient coordinates may alter the action and its dimension.
The comparison needs only the compressed matrices and the source Gram
matrix, which remain indexed in the same Gaussian coordinates. -/

set_option autoImplicit false
set_option maxHeartbeats 1050000
set_option maxRecDepth 24000

namespace LeanProofs.IPRA.Analysis.GaussianMatrixEnergy

open_ipra
open RationalMatrixAlgebra
open RationalMatrixAverages (defectBody defectData defect_at subst_defectData)
open RationalMetricTraceInequalities (rectMetricAdjoint subst_rectMetricAdjoint)
open RationalProjectedEnergy (gramOp)
open RationalRealification (realify_id)

variable {n : ℕ} {Γ : List (Fm PTm n)} {V U R T : PTm 2}
  {G A W k m s N v u r t i : PTm n}

def compressionRow (V U : PTm 2) (G A W k m s v u i : PTm n) :=
  let L := rectMetricAdjoint G (sourceMetric s) A k (s*two)
  let B := matMul (matMul L (inst2 V i v) (s*two) k k) A (s*two) k (s*two)
  matEq B (realified (compressed (identityMat m) W (inst2 U i u) m s) s s) (s*two) (s*two)

ipra_subst compressionRow [subst_matEq,subst_matMul,subst_rectMetricAdjoint,subst_sourceMetric,
  subst_inst2,subst_realified,subst_compressed,subst_identityMat]

def compressionRows (V U : PTm 2) (G A W k m s N v u : PTm n) :=
  Fm.all (lt (var 0) (Syn.shift N) ⟶
    compressionRow V U (Syn.shift G) (Syn.shift A) (Syn.shift W) (Syn.shift k)
      (Syn.shift m) (Syn.shift s) (Syn.shift v) (Syn.shift u) (var 0))

ipra_subst compressionRows [Syn.shift_subst,Syn.subst_shift,subst_compressionRow]

theorem compressionRows_at (h : Γ ⊢[PRAAx] compressionRows V U G A W k m s N v u)
    (hi : Γ ⊢[PRAAx] lt i N) : Γ ⊢[PRAAx] compressionRow V U G A W k m s v u i := by
  ipra_elim h at i with [hi] using [compressionRows,subst_compressionRow]

theorem realizes_defects (rows : Γ ⊢[PRAAx] compressionRows V U G A W k m s N v u)
    (h : Γ ⊢[PRAAx] realizes R T s N r t) :
    Γ ⊢[PRAAx] realizes (defectBody V R) (errors U T) s N
      (defectData (rectMetricAdjoint G (sourceMetric s) A k (s*two)) A (s*two) k v r)
      (errorData (identityMat m) W m s u t) := by
  unfold realizes
  ipra_enter [hi] with [rows,h] using [subst_compressionRows,subst_realizes,subst_matEq,subst_realified,
    subst_rectMetricAdjoint,subst_sourceMetric,subst_inst2,subst_defectData,subst_errorData,subst_identityMat]
  ipra_rw [defect_at _ _ _ _ _ _ _ _ _,errors_at _ _ _ _ _ _ _ _ _]
    using [subst_matEq,subst_realified,RationalMatrixTraceAndProjectors.subst_matSub]
  exact realizes_sub (compressionRows_at rows hi) (realizes_at h hi)

#print axioms compressionRows_at
#print axioms realizes_defects

end LeanProofs.IPRA.Analysis.GaussianMatrixEnergy
