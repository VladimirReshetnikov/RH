import IPRADerivations.Analysis.LinearAlgebra.Local.RationalMatrixAlgebra
import IPRADerivations.Analysis.RationalArithmetic.FiniteSums.Reindexing.GaussianRationalPermutationSum

/-! # Reindex rational matrix rows by left multiplication

Build the matrix from actual rows of the identity. Row selection
only needs a map into the index range. An inverse law on the indices
then gives the corresponding inverse law on the matrices. -/

set_option autoImplicit false
set_option maxHeartbeats 1000000
set_option maxRecDepth 16000

namespace LeanProofs.IPRA.Analysis.RationalPermutationMatrix

open_ipra
open LeanProofs.IPRA.Foundations.MasterCertificate (sequence subst_sequence sequence_decode entry subst_entry)
open LeanProofs.IPRA.Foundations.SequenceComposition (entry_congr)
open GaussianPolynomialDeterminantTerms (cell subst_cell)
open GaussianRationalPermutationSum (boundedRange subst_boundedRange range_at inverseLaw subst_inverseLaw inverse_at)
open RationalArgmin (rationalEq subst_rationalEq)
open RationalDivision (rationalEq_of_eq rationalEq_trans)
open RationalMatrixAlgebra (identityMat subst_identityMat matMul subst_matMul matMul_cell
  matMul_id_left matEq matEqRow matEq_at cell_congr)
open RationalRowSpanGaussianEmbedding (combination_congr)

variable {n : ℕ} {Γ : List (Fm PTm n)}
variable {p q : PTm 2} {N K z i j : PTm n}

private def row (p : PTm 2) : PTm 2 :=
  entry (fstT (var 1)) (inst2 p (var 0) (sndT (var 1)))

def selectRows (p : PTm 2) (N z A : PTm n) := sequence (row p) N (pairT A z)
def matrix (p : PTm 2) (N z : PTm n) := selectRows p N z (identityMat N)

ipra_subst selectRows [subst_sequence]
ipra_subst matrix [subst_selectRows,subst_identityMat]

theorem select_row (p : PTm 2) (z A : PTm n) (hi : Γ ⊢[PRAAx] lt i N) :
    Γ ⊢[PRAAx] entry (selectRows p N z A) i ≐ entry A (inst2 p i z) := by
  refine (sequence_decode _ hi).eqTrans ?_
  change Γ ⊢[PRAAx] Syn.subst ![i,pairT A z] (row p) ≐ _
  simp only [row,subst_entry,subst_inst2,subst_fstT,subst_sndT,
    Syn.subst_var,Matrix.cons_val_zero,Matrix.cons_val_one]
  exact entry_congr (fst_pair _ _) (congrInst2 _ (.eqRefl _) (snd_pair _ _))

theorem select_at (p : PTm 2) (z A j : PTm n) (hi : Γ ⊢[PRAAx] lt i N) :
    Γ ⊢[PRAAx] cell (selectRows p N z A) i j ≐ cell A (inst2 p i z) j :=
  entry_congr (select_row p z A hi) (.eqRefl j)

theorem matrix_at (p : PTm 2) (z : PTm n) (hi : Γ ⊢[PRAAx] lt i N) (_hj : Γ ⊢[PRAAx] lt j N) :
    Γ ⊢[PRAAx] cell (matrix p N z) i j ≐ cell (identityMat N) (inst2 p i z) j :=
  select_at _ _ _ _ hi

theorem mul_at (A : PTm n) (range : Γ ⊢[PRAAx] boundedRange p N z)
    (hi : Γ ⊢[PRAAx] lt i N) (hj : Γ ⊢[PRAAx] lt j K) :
    Γ ⊢[PRAAx] rationalEq (cell (matMul (matrix p N z) A N N K) i j) (cell A (inst2 p i z) j) := by
  have hpi := range_at p _ _ _ range hi
  refine rationalEq_trans (rationalEq_of_eq ?_) (matEq_at (matMul_id_left A N K) hpi hj)
  exact (matMul_cell _ _ _ _ _ _ _ hi hj).eqTrans
    ((combination_congr (.eqRefl _) (.eqRefl _) (select_row p z (identityMat N) hi) (.eqRefl _)).eqTrans
      (matMul_cell _ _ _ _ _ _ _ hpi hj).eqSymm)

theorem mul_select (A K : PTm n) (range : Γ ⊢[PRAAx] boundedRange p N z) :
    Γ ⊢[PRAAx] matEq (matMul (matrix p N z) A N N K) (selectRows p N z A) N K := by
  unfold matEq matEqRow
  ipra_enter [hi,hj] with [range] using [subst_boundedRange,subst_rationalEq,subst_cell,
    subst_matMul,subst_matrix,subst_selectRows]
  exact rationalEq_trans (mul_at _ range hi hj) (rationalEq_of_eq (select_at _ _ _ _ hi).eqSymm)

theorem mul_inverse (range : Γ ⊢[PRAAx] boundedRange p N z)
    (inv : Γ ⊢[PRAAx] inverseLaw p q N z) :
    Γ ⊢[PRAAx] matEq (matMul (matrix p N z) (matrix q N z) N N N) (identityMat N) N N := by
  unfold matEq matEqRow
  ipra_enter [hi,hj] with [range,inv] using [subst_boundedRange,subst_inverseLaw,subst_rationalEq,
    subst_cell,subst_matMul,subst_matrix,subst_identityMat]
  refine rationalEq_trans (mul_at _ range hi hj) (rationalEq_of_eq ?_)
  exact (matrix_at _ _ (range_at _ _ _ _ range hi) hj).eqTrans
    (cell_congr (.eqRefl _) (inverse_at _ _ _ _ _ inv hi) (.eqRefl _))

#print axioms matrix_at
#print axioms mul_at
#print axioms mul_select
#print axioms mul_inverse

end LeanProofs.IPRA.Analysis.RationalPermutationMatrix
