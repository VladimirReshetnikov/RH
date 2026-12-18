import IPRADerivations.Core.SpecializeTactic
import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalBlockBases
import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalPositiveDefiniteEquivalence

/-! # Block sums of positive definite rational matrices -/

set_option autoImplicit false

namespace LeanProofs.IPRA.Analysis.RationalFullRankSolver

open_ipra
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry)
open RationalOrthogonalBasis (symmetric_zero positivePivots_zero)
open RationalPositiveDefiniteEquivalence (symmetric_blockDiagMat positivePivots_blockDiagMat)
open RationalSymmetricFactorization (symmetric positivePivots subst_symmetric subst_positivePivots)

variable {n : ℕ} {Γ : List (Fm PTm n)} {X m N : PTm n}

def positiveBlocks (X m N : PTm n) :=
  let A := entry (Syn.shift X) (var 0)
  Fm.all (lt (var 0) (Syn.shift N) ⟶
    symmetric A (Syn.shift m) ⋏ positivePivots A (Syn.shift m))

ipra_subst positiveBlocks [Syn.shift_subst,Syn.subst_shift,subst_symmetric,subst_positivePivots,subst_entry]

theorem positive_blocks (h : Γ ⊢[PRAAx] positiveBlocks X m N) :
    Γ ⊢[PRAAx] symmetric (blockBases X m N) (N*m) ⋏ positivePivots (blockBases X m N) (N*m) := by
  ipra_binduct_upto N using [subst_symmetric,subst_positivePivots,subst_blockBases]
  · ipra_rw [zero_mul] using [subst_symmetric,subst_positivePivots]
    exact .andI (symmetric_zero _) (positivePivots_zero _)
  · ipra_step [ih,hi] with [h] using [subst_positiveBlocks,subst_symmetric,subst_positivePivots,subst_blockBases]
    ipra_rw [blockBases_succ,succ_mul] using [subst_symmetric,subst_positivePivots]
    ipra_specialize h at (var 0) as a with [hi] using
      [positiveBlocks,subst_symmetric,subst_positivePivots,subst_entry]
    exact .andI (symmetric_blockDiagMat _ _ _ _ ih.andE₁ a.andE₁)
      (positivePivots_blockDiagMat _ _ _ _ ih.andE₁ ih.andE₂ a.andE₁ a.andE₂)

#print axioms positive_blocks

end LeanProofs.IPRA.Analysis.RationalFullRankSolver
