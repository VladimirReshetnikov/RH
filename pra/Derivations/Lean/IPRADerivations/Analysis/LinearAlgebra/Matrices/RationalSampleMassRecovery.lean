import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalRowMass
import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalSampledKernel
import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalKernelAgreement
import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalFullProduct

/-! # Recovering a fixed matrix from a weighted sampling rule

Let K be the projector onto the kernel of J. It is enough to
approximate V K by H times a small sample table, where V has
independent columns. The separation threshold involves only V K,
the row mass of H and the error bounds. A direct approximation
of K can use the unit gap on its diagonal instead. -/

set_option autoImplicit false
set_option maxHeartbeats 1420000
set_option maxRecDepth 27700

namespace LeanProofs.IPRA.Analysis.RationalInnerInverse

open_ipra

open RationalFullRankSolver (fullColumns full_of_recovery)
open RationalMatrixAlgebra
open RationalMatrixTraceAndProjectors (matSub matAdd_sub_cancel)

variable {n : ℕ} {Γ : List (Fm PTm n)}
  {J V H G Y W p m b k A B D E T : PTm n}

theorem small_of_mass_recovery (ht : Γ ⊢[PRAAx] le one T) (hd : Γ ⊢[PRAAx] le one D)
    (hh : Γ ⊢[PRAAx] rowMass H G p m A D) (hy : Γ ⊢[PRAAx] smallEntries Y m k B T)
    (near : Γ ⊢[PRAAx] smallEntries (matSub W (matMul H Y p m k) p k) p k E T) :
    Γ ⊢[PRAAx] smallEntries W p k (E+A*B) T :=
  smallEntries_congr (matAdd_sub_cancel _ _ _ _)
    (smallEntries_add ht near (smallEntries_left_mass ht hd hh hy))

theorem full_of_mass_recovery (hd : Γ ⊢[PRAAx] le one D)
    (hh : Γ ⊢[PRAAx] rowMass H G k m A D) (hy : Γ ⊢[PRAAx] smallEntries Y m k B T)
    (near : Γ ⊢[PRAAx] smallEntries (matSub (kernel J b k) (matMul H Y k m k) k k) k k E T)
    (gap : Γ ⊢[PRAAx] lt (E+A*B) T) :
    Γ ⊢[PRAAx] fullColumns J b k :=
  full_of_small_diagonal gap (smallDiagonal_of_entries
    (small_of_mass_recovery (le_trans (Common.one_le_succ _) gap) hd hh hy near))

theorem full_of_reference_recovery (hd : Γ ⊢[PRAAx] le one D)
    (hv : Γ ⊢[PRAAx] fullColumns V p k)
    (hh : Γ ⊢[PRAAx] rowMass H G p m A D) (hy : Γ ⊢[PRAAx] smallEntries Y m k B T)
    (near : Γ ⊢[PRAAx] smallEntries (matSub (matMul V (kernel J b k) p k k)
      (matMul H Y p m k) p k) p k E T)
    (gap : Γ ⊢[PRAAx] lt ((E+A*B)*succ (matMul V (kernel J b k) p k k)) T) :
    Γ ⊢[PRAAx] fullColumns J b k := by
  have ht := le_trans (Common.one_le_succ _) gap
  have z := matEq_zero_of_smallEntries gap (small_of_mass_recovery ht hd hh hy near)
  exact full_of_recovery hv (factor_zero z)

#print axioms small_of_mass_recovery
#print axioms full_of_mass_recovery
#print axioms full_of_reference_recovery

end LeanProofs.IPRA.Analysis.RationalInnerInverse
