import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalKernelAgreement
import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalKernelSections

/-! # Testing vanishing on sections by membership in a row space

For the section im E ∩ ker B ∩ ker Tᵢ, the exact test on L is that
every row of L E belongs to the span of the rows of B E and Tᵢ E.
A single inner inverse computes all coefficients simultaneously. -/

set_option autoImplicit false
set_option maxHeartbeats 580000

namespace LeanProofs.IPRA.Analysis

open_ipra
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry)
open RationalBlockTriangular (zeroMat subst_zeroMat matMul_zero_right)
open RationalMatrixAlgebra

namespace RationalInnerInverse

variable {n : ℕ} {Γ : List (Fm PTm n)} {A B X m b r d : PTm n}

def inRows (B A b m r : PTm n) :=
  matEq A (matMul (correction A B r b m) B r b m) r m

ipra_subst inRows [subst_matEq,subst_matMul,subst_correction]

theorem rows_kill (h : Γ ⊢[PRAAx] inRows B A b m r)
    (z : Γ ⊢[PRAAx] matEq (matMul B X b m d) (zeroMat b d) b d) :
    Γ ⊢[PRAAx] matEq (matMul A X r m d) (zeroMat r d) r d :=
  matEq_trans (matMul_congr_left X r m d h)
    (matEq_trans (matMul_assoc _ _ _ _ _ _ _)
      (matEq_trans (matMul_congr_right _ r b d z) (matMul_zero_right _ _ _ _)))

theorem rows_of_factor (eq : Γ ⊢[PRAAx] matEq A (matMul X B r b m) r m) :
    Γ ⊢[PRAAx] inRows B A b m r :=
  factor_zero (matEq_trans (matMul_congr_left _ r m m eq)
    (matEq_trans (matMul_assoc _ _ _ _ _ _ _)
      (matEq_trans (matMul_congr_right X r b m (kernel_zero _ _ _)) (matMul_zero_right _ _ _ _))))

end RationalInnerInverse

namespace RationalKernelSections

open RationalInnerInverse (inRows subst_inRows kernel_zero factor_zero rows_kill)

variable {n : ℕ} {Γ : List (Fm PTm n)} {L E B T r m d k h N : PTm n}

def coveredRows (L E B T r m d k h N : PTm n) :=
  Fm.all (lt (var 0) (Syn.shift N) ⟶
    let U := system (Syn.shift E) (Syn.shift B) (entry (Syn.shift T) (var 0))
      (Syn.shift m) (Syn.shift d) (Syn.shift k) (Syn.shift h)
    inRows U (matMul (Syn.shift L) (Syn.shift E) (Syn.shift r) (Syn.shift m) (Syn.shift d))
      (Syn.shift k + Syn.shift h) (Syn.shift d) (Syn.shift r))

ipra_subst coveredRows [subst_inRows,subst_matMul,subst_system,subst_entry,
  Syn.shift_subst,Syn.subst_shift]

theorem kills_of_rows (hL : Γ ⊢[PRAAx] coveredRows L E B T r m d k h N) :
    Γ ⊢[PRAAx] killsBlocks L E B T r m d k h N := by
  unfold killsBlocks
  ipra_enter [hi] using [subst_matEq,subst_matMul,subst_block,subst_entry,subst_zeroMat]
  have z := rows_kill (hL.allOpen.wk.impE hi) (kernel_zero _ _ _)
  exact matEq_trans (matEq_symm (matMul_assoc _ _ _ _ _ _ _)) z

theorem rows_of_kills (hL : Γ ⊢[PRAAx] killsBlocks L E B T r m d k h N) :
    Γ ⊢[PRAAx] coveredRows L E B T r m d k h N := by
  unfold coveredRows
  ipra_enter [hi] using [subst_inRows,subst_system,subst_matMul,subst_entry]
  exact factor_zero (matEq_trans (matMul_assoc _ _ _ _ _ _ _) (hL.allOpen.wk.impE hi))

#print axioms kills_of_rows
#print axioms rows_of_kills

end RationalKernelSections

end LeanProofs.IPRA.Analysis
