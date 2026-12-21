import IPRADerivations.Analysis.LinearAlgebra.Local.RationalLocalDefect

/-! # Row projections and rectangular block assembly -/

set_option autoImplicit false
set_option maxHeartbeats 560000

namespace LeanProofs.IPRA.Analysis.RationalBlockPartitions

open_ipra
open GaussianPolynomialDeterminantTerms (subst_cell)
open RationalArgmin (subst_rationalEq)
open RationalDivision (rationalEq_of_eq)
open RationalBlockMatrices (blockDiagMat subst_blockDiagMat hcatMat vcatMat subst_hcatMat subst_vcatMat
  hcatMat_left hcatMat_right vcatMat_top vcatMat_bot subMat
  blockDiagMat_tl blockDiagMat_tr blockDiagMat_bl blockDiagMat_br)
open RationalBlockTriangular
  (zeroMat subst_zeroMat zeroMat_at matEq_hcatMat matEq_vcatMat matAdd_zero_left matAdd_zero_right
   matAdd_congr_matEq matMul_zero_left matMul_hcat_vcat matMul_vcat_left)
open RationalLocalDefect (matEq_identityMat_blockDiag)
open RationalLocalLattice (matMul_hcat_right)
open RationalMatrixAlgebra

variable {n : ℕ} {Γ : List (Fm PTm n)}

/-- Assemble four rectangular matrices in two block rows. -/
def blocks (A B C D p q r s : PTm n) :=
  vcatMat (hcatMat A B p r s) (hcatMat C D q r s) p q (r+s)

ipra_subst blocks [subst_hcatMat,subst_vcatMat]

/-- Congruence of `blocks A B C D p q r s` in all four blocks. -/
theorem matEq_blocks {A A' B B' C C' D D' p q r s : PTm n}
    (hA : Γ ⊢[PRAAx] matEq A A' p r) (hB : Γ ⊢[PRAAx] matEq B B' p s)
    (hC : Γ ⊢[PRAAx] matEq C C' q r) (hD : Γ ⊢[PRAAx] matEq D D' q s) :
    Γ ⊢[PRAAx] matEq (blocks A B C D p q r s) (blocks A' B' C' D' p q r s) (p + q) (r + s) :=
  matEq_vcatMat (matEq_hcatMat hA hB) (matEq_hcatMat hC hD)

/-- Partitioning any `(p + q) × (r + s)` matrix into its four `subMat` blocks. -/
theorem matEq_blocks_subMat (M p q r s : PTm n) :
    Γ ⊢[PRAAx] matEq M
      (blocks (subMat M zero zero p r) (subMat M zero r p s)
        (subMat M p zero q r) (subMat M p r q s) p q r s)
      (p + q) (r + s) :=
  RationalLocalDefect.matEq_rectangular_blocks M p q r s

def upper (a b : PTm n) := hcatMat (identityMat a) (zeroMat a b) a a b
def lower (a b : PTm n) := hcatMat (zeroMat b a) (identityMat b) b a b

ipra_subst upper [subst_hcatMat,subst_identityMat,subst_zeroMat]
ipra_subst lower [subst_hcatMat,subst_identityMat,subst_zeroMat]

theorem top (A B a b m : PTm n) :
    Γ ⊢[PRAAx] matEq (matMul (upper a b) (vcatMat A B a b m) a (a+b) m) A a m :=
  matEq_trans (matMul_hcat_vcat _ _ A B a a b m)
    (matEq_trans (matAdd_congr_matEq (matMul_id_left A a m) (matMul_zero_left a b m B))
      (matAdd_zero_right A a m))

theorem bot (A B a b m : PTm n) :
    Γ ⊢[PRAAx] matEq (matMul (lower a b) (vcatMat A B a b m) b (a+b) m) B b m :=
  matEq_trans (matMul_hcat_vcat _ _ A B b a b m)
    (matEq_trans (matAdd_congr_matEq (matMul_zero_left b a m A) (matMul_id_left B b m))
      (matAdd_zero_left B b m))

/-- Recover a matrix from the two coordinate projections of its rows. -/
theorem block_rows (A B p q : PTm n) :
    Γ ⊢[PRAAx] matEq (blockDiagMat A B p q)
      (vcatMat (hcatMat A (zeroMat p q) p p q) (hcatMat (zeroMat q p) B q p q) p q (p+q))
      (p+q) (p+q) := by
  unfold matEq matEqRow
  ipra_enter [hi, hj] using [subst_cell, subst_rationalEq, subst_blockDiagMat, subst_vcatMat,
    subst_hcatMat, subst_zeroMat]
  ipra_scope [i, j] _ _ shifting [p]
  refine rationalEq_of_eq (Prf.eqSymm ?_)
  ipra_cases (lt_or_le i p') as [upperRow, lowerRow] with [hi, hj]
  · refine (vcatMat_top _ _ _ _ _ _ _ upperRow hj).eqTrans ?_
    ipra_cases (lt_or_le j p') as [leftCol, rightCol] with [upperRow, hj]
    · exact (hcatMat_left _ _ _ _ _ _ _ upperRow leftCol).eqTrans
        (blockDiagMat_tl _ _ _ _ _ _ upperRow leftCol).eqSymm
    exact (hcatMat_right _ _ _ _ _ _ _ upperRow rightCol hj).eqTrans
      ((zeroMat_at _ _ _ _ upperRow (Order.monus_lt_of_le_of_lt_add rightCol hj)).eqTrans
        (blockDiagMat_tr _ _ _ _ _ _ upperRow rightCol hj).eqSymm)
  refine (vcatMat_bot _ _ _ _ _ _ _ lowerRow hi hj).eqTrans ?_
  have row := Order.monus_lt_of_le_of_lt_add lowerRow hi
  ipra_cases (lt_or_le j p') as [leftCol, rightCol] with [row, lowerRow, hi, hj]
  · exact (hcatMat_left _ _ _ _ _ _ _ row leftCol).eqTrans
      ((zeroMat_at _ _ _ _ row leftCol).eqTrans (blockDiagMat_bl _ _ _ _ _ _ lowerRow hi leftCol).eqSymm)
  exact (hcatMat_right _ _ _ _ _ _ _ row rightCol hj).eqTrans
    (blockDiagMat_br _ _ _ _ _ _ lowerRow hi rightCol hj).eqSymm

/-- The identity has identity blocks on the diagonal and zero blocks off it. -/
theorem identity_blocks (p q : PTm n) :
    Γ ⊢[PRAAx] matEq (identityMat (p+q))
      (blocks (identityMat p) (zeroMat p q) (zeroMat q p) (identityMat q) p q p q) (p+q) (p+q) :=
  matEq_trans (matEq_identityMat_blockDiag p q) (block_rows _ _ p q)

theorem split_rows (X p q r : PTm n) :
    let U := upper p q
    let V := lower p q
    Γ ⊢[PRAAx] matEq X (vcatMat (matMul U X p (p+q) r) (matMul V X q (p+q) r) p q r) (p+q) r := by
  exact matEq_trans (matEq_symm (matMul_id_left X (p+q) r))
    (matEq_trans (matMul_congr_left X (p+q) (p+q) r (identity_blocks p q)) (matMul_vcat_left _ _ X p q _ r))

theorem interchange (A B C D p q r s : PTm n) :
    Γ ⊢[PRAAx] matEq (hcatMat (vcatMat A C p q r) (vcatMat B D p q s) (p+q) r s)
      (vcatMat (hcatMat A B p r s) (hcatMat C D q r s) p q (r+s)) (p+q) (r+s) := by
  refine matEq_trans (split_rows _ p q _) (matEq_vcatMat ?_ ?_)
  · exact matEq_trans (matMul_hcat_right _ _ _ p _ r s) (matEq_hcatMat (top A C p q r) (top B D p q s))
  exact matEq_trans (matMul_hcat_right _ _ _ q _ r s) (matEq_hcatMat (bot A C p q r) (bot B D p q s))

#print axioms matEq_blocks
#print axioms matEq_blocks_subMat
#print axioms identity_blocks
#print axioms top
#print axioms bot
#print axioms block_rows
#print axioms interchange

end LeanProofs.IPRA.Analysis.RationalBlockPartitions
