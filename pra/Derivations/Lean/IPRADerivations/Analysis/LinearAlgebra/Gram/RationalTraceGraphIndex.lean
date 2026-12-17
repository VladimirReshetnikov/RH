import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalTraceEntryProduct
import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalGraphKernel

/-! # A diagonal index on the original columns suffices on the graph

The adjoined coordinates contribute zero columns to the test matrix.
Keep the determinant factor and pad its coordinate matrix by zero. -/

set_option autoImplicit false
set_option maxHeartbeats 550000

namespace LeanProofs.IPRA.Analysis.PairedDiscriminants

open_ipra
open RationalBlockTriangular (matEq_hcatMat matMul_zero_right)
open RationalGraphKernel (pad)
open RationalIntegralBlocks (integer_hcat integer_zero)
open RationalLocalLattice (matMul_hcat_right)
open RationalMatrixAlgebra

variable {n : ℕ} {Γ : List (Fm PTm n)} {R k f q e z : PTm n}

def EntryFactor.onGraph (a : EntryFactor n) (e m k : PTm n) : EntryFactor n :=
  ⟨a.matrix, pad a.coordinates e m k⟩

theorem EntryFactor.check_graph {a : EntryFactor n} (m : PTm n)
    (ok : Γ ⊢[PRAAx] a.check R k e z) :
    Γ ⊢[PRAAx] (a.onGraph e m k).check (pad R e m k) (m+k) e z := by
  unfold check at ok
  ipra_rcases ok as ⟨im,ic,eq,lower⟩
  refine .andI im (.andI (integer_hcat (integer_zero e m) ic) (.andI ?_ lower))
  exact matEq_trans (matEq_hcatMat (matEq_symm (matMul_zero_right e e m a.matrix)) eq)
    (matEq_symm (matMul_hcat_right _ _ _ e e m k))

def EntryIndex.onGraph (a : EntryIndex n) (m k f q : PTm n) : EntryIndex n :=
  .factor ((a.extract k f q).onGraph (two*(two*f)) m k)

theorem EntryIndex.check_graph {a : EntryIndex n} (m R k : PTm n)
    (ok : Γ ⊢[PRAAx] a.check R k f q) :
    Γ ⊢[PRAAx] (a.onGraph m k f q).check (pad R (two*(two*f)) m k) (m+k) f q :=
  EntryFactor.check_graph m (check_extract R k ok)

#print axioms EntryFactor.check_graph
#print axioms EntryIndex.check_graph

end LeanProofs.IPRA.Analysis.PairedDiscriminants
