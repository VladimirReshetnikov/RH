import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalTraceEntryIndex

/-! # Preserve an integral left factor through rectangular changes of columns -/

set_option autoImplicit false
set_option maxHeartbeats 2500000
set_option maxRecDepth 22000

namespace LeanProofs.IPRA.Analysis.PairedDiscriminants.EntryFactor

open_ipra
open RationalIntegralBlocks (integerRect integer_mul)
open RationalMatrixAlgebra

variable {n : ℕ} {Γ : List (Fm PTm n)}
variable {R X k e z p : PTm n} {a : EntryFactor n}

def transform (a : EntryFactor n) (X e k p : PTm n) : EntryFactor n :=
  ⟨a.matrix, matMul a.coordinates X e k p⟩

theorem check_transform (ok : Γ ⊢[PRAAx] a.check R k e z)
    (ix : Γ ⊢[PRAAx] integerRect X k p) :
    Γ ⊢[PRAAx] (a.transform X e k p).check (matMul R X e k p) p e z := by
  unfold check at ok
  ipra_rcases ok as ⟨im,ic,eq,lower⟩
  have product := matEq_trans (matMul_congr_left X e k p eq)
    (matMul_assoc a.matrix a.coordinates X e e k p)
  exact .andI im (.andI (integer_mul ic ix) (.andI product lower))

#print axioms check_transform

end LeanProofs.IPRA.Analysis.PairedDiscriminants.EntryFactor
