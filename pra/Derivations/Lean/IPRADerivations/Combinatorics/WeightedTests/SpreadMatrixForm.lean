import IPRADerivations.Combinatorics.WeightedTests.SpreadResidueMatrix
import IPRADerivations.Combinatorics.WeightedTests.SpreadResidueHomogeneous
import IPRADerivations.Combinatorics.WeightedTests.SpreadResiduePermute

/-! # Evaluate the leading blocks by packed matrix multiplication

For a sample s, width k and shared data t, the program R reads
the rows of the block from the parameter (s,k,t). Both linearity
tests for the kernel count follow from the coordinate calculation. -/

set_option autoImplicit false
set_option maxHeartbeats 900000
set_option maxRecDepth 7500

namespace LeanProofs.IPRA.Combinatorics.WeightedTests.ResiduePivot

open_ipra
open LeanProofs.IPRA.AnalyticNumberTheory.GRH (rem_rem' rem_mul_congr)

variable {n : ℕ} {Γ : List (Fm PTm n)}
variable {R Q : PTm 2} {q k s t v : PTm n}

def blockImage (R : PTm 2) (q k s t v : PTm n) := matVec R q k v (pairT s (pairT k t))

ipra_subst blockImage [subst_matVec]

def matrixForm (R Q : PTm 2) : PTm 2 :=
  let z := var 1
  let kt := sndT (sndT z)
  let q := inst2 Q zero (sndT kt)
  let k := fstT kt
  dot q k (var 0) (blockImage R q k (fstT z) (sndT kt) (fstT (sndT z)))

theorem matrixForm_at (R : PTm 2) (k s v i : PTm n) (read : Γ ⊢[PRAAx] inst2 Q zero t ≐ q) :
    Γ ⊢[PRAAx] inst2 (matrixForm R Q) i (argument s v k t) ≐
      dot q k i (blockImage R q k s t v) := by
  unfold argument
  change Γ ⊢[PRAAx] Syn.subst ![i,pairT s (pairT v (pairT k t))] (matrixForm R Q) ≐ _
  simp only [matrixForm,subst_dot,subst_blockImage,subst_inst2,subst_fstT,subst_sndT,
    Syn.subst_var,PTm.subst_zero,Matrix.cons_val_zero,Matrix.cons_val_one]
  ipra_pair_simp using [subst_dot,subst_blockImage,subst_inst2]
  ipra_rw [read] using [subst_dot,subst_blockImage]

theorem matrix_linear (R : PTm 2) (k s v : PTm n)
    (read : Γ ⊢[PRAAx] inst2 Q zero t ≐ q) (hq : Γ ⊢[PRAAx] le one q) :
    Γ ⊢[PRAAx] linearForm (matrixForm R Q) q k (argument s v k t) := by
  refine .andI ?_ ?_
  · unfold scalarForm
    ipra_enter [_hi] with [read,hq] using [subst_inst2,subst_scalarAt,subst_argument]
    unfold scalarAt
    ipra_enter [_ha] with [read,hq] using [subst_inst2,subst_scaled,subst_argument]
    ipra_rw [matrixForm_at R _ _ _ _ read,matrixForm_at R _ _ _ _ read]
    exact dot_scaled _ _ _ _ hq
  · ipra_enter [_hi] with [read,hq] using [subst_inst2,subst_additiveAt,subst_argument]
    unfold additiveAt
    ipra_enter [_hj] with [read,hq] using [subst_inst2,subst_plusVec,subst_argument]
    ipra_rw [matrixForm_at R _ _ _ _ read,matrixForm_at R _ _ _ _ read,matrixForm_at R _ _ _ _ read]
    exact dot_plus _ _ _ _ hq

theorem matrix_cell (R : PTm 2) (k s v a i : PTm n)
    (read : Γ ⊢[PRAAx] inst2 Q zero t ≐ q) (hq : Γ ⊢[PRAAx] le one q) :
    Γ ⊢[PRAAx] homogeneousCell (matrixForm R Q) q k s t v a i := by
  unfold homogeneousCell
  ipra_rw [matrixForm_at R _ _ _ _ read,matrixForm_at R _ _ _ _ read]
  unfold blockImage
  ipra_rw [matVec_scaled R _ _ _ _ hq] using [subst_dot]
  have pos := Common.pos_of_one_le hq
  exact (dot_scaled_right _ _ _ _ hq).eqTrans (rem_mul_congr pos (.eqRefl _) (rem_rem' _ pos))

theorem matrix_homogeneous (R : PTm 2) (G k : PTm n)
    (read : Γ ⊢[PRAAx] inst2 Q zero t ≐ q) (hq : Γ ⊢[PRAAx] le one q) :
    Γ ⊢[PRAAx] homogeneous (matrixForm R Q) G q k t := by
  unfold homogeneous
  ipra_enter [_hs] with [read,hq] using [subst_inst2,subst_homogeneousRow]
  unfold homogeneousRow
  ipra_enter [_hv] with [read,hq] using [subst_inst2,subst_homogeneousVector]
  unfold homogeneousVector
  ipra_enter [_ha] with [read,hq] using [subst_inst2,subst_homogeneousAt]
  unfold homogeneousAt
  ipra_enter [_hi] with [read,hq] using [subst_inst2,subst_homogeneousCell]
  exact matrix_cell _ _ _ _ _ _ read hq

#print axioms matrix_linear
#print axioms matrix_homogeneous

end LeanProofs.IPRA.Combinatorics.WeightedTests.ResiduePivot
