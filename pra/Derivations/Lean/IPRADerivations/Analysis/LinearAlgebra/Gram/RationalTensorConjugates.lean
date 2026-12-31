import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalConjugatePair
import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalTraceOrderTables
import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalTraceTensorBlock

/-! # Extension of conjugate multiplication matrices through a tensor product

A multiplication matrix on the second factor acts by the same diagonal
block on every copy. The two factors of the conjugation matrix act
independently, preserving the conjugate pair.
-/

set_option autoImplicit false
set_option maxHeartbeats 850000
set_option maxRecDepth 22000

namespace LeanProofs.IPRA.Analysis.RationalMetricGraph.TraceOrder

open_ipra
open RationalKroneckerProduct (matKron_congr_matEq matMul_matKron)
open RationalMatrixAlgebra
open RationalNormRows (conjugatePair)
open RationalStarAlgebraTraceForm (algCoords blockMetric inRegAlg inRegAlg_congr_matEq)

variable {n : ℕ} {Γ : List (Fm PTm n)} {A B : TraceOrder n} {X Y : PTm n}

def extendMatrix (A B : TraceOrder n) (X : PTm n) := blockMetric X A.dim B.dim

theorem extend_regular (ha : Γ ⊢[PRAAx] A.valid) (hb : Γ ⊢[PRAAx] B.valid)
    (f : Γ ⊢[PRAAx] inRegAlg B.E B.a B.dim X) :
    let T := A.tensor B
    Γ ⊢[PRAAx] inRegAlg T.E T.a T.dim (A.extendMatrix B X) := by
  have reg := right_regular (algCoords X B.a B.dim) ha.andE₂.andE₁.andE₁ hb.andE₂.andE₁.andE₁
    (Common.one_le_mul _ _ ha.andE₁ hb.andE₁)
  exact inRegAlg_congr_matEq
    (matKron_congr_matEq (matEq_refl (identityMat A.dim) A.dim A.dim) (matEq_symm f)) reg

theorem tensor_conjugates (ha : Γ ⊢[PRAAx] A.valid) (hb : Γ ⊢[PRAAx] B.valid)
    (f : Γ ⊢[PRAAx] conjugatePair B.E B.a B.C B.dim X Y) :
    let T := A.tensor B
    Γ ⊢[PRAAx] conjugatePair T.E T.a T.C T.dim (A.extendMatrix B X) (A.extendMatrix B Y) := by
  intro T
  refine .andI (extend_regular ha hb f.andE₁) (.andI (extend_regular ha hb f.andE₂.andE₁) ?_)
  have swap := matEq_trans (matMul_id_right (Γ := Γ) A.C A.dim A.dim)
    (matEq_symm (matMul_id_left A.C A.dim A.dim))
  exact matEq_trans (matMul_matKron _ _ _ _ _ _ _ _ _ _)
    (matEq_trans (matKron_congr_matEq swap f.andE₂.andE₂)
      (matEq_symm (matMul_matKron _ _ _ _ _ _ _ _ _ _)))

#print axioms extend_regular
#print axioms tensor_conjugates

end LeanProofs.IPRA.Analysis.RationalMetricGraph.TraceOrder
