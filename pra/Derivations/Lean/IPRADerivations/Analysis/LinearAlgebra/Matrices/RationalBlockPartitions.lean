import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalMatrixSlices

/-! # Row projections, rectangular block assembly and products with block rows -/

set_option autoImplicit false
set_option maxHeartbeats 560000

namespace LeanProofs.IPRA.Analysis.RationalBlockPartitions

open_ipra
open LeanProofs.IPRA.AnalyticNumberTheory.Primes (prime)
open GaussianPolynomialDeterminantTerms (subst_cell)
open RationalArgmin (subst_rationalEq)
open RationalDivision (rationalEq_of_eq)
open RationalBlockMatrices (blockDiagMat subst_blockDiagMat hcatMat vcatMat subst_hcatMat subst_vcatMat
  hcatMat_left hcatMat_right vcatMat_top vcatMat_bot subMat integralRect_vcatMat integralRect_hcatMat
  blockDiagMat_tl blockDiagMat_tr blockDiagMat_bl blockDiagMat_br)
open RationalBlockTriangular
  (zeroMat subst_zeroMat zeroMat_at integralRect_zeroMat matAdd subst_matAdd
   matEq_hcatMat matEq_vcatMat matAdd_zero_left matAdd_zero_right
   matAdd_congr_matEq matMul_zero_left matMul_zero_right matMul_hcat_vcat matMul_vcat_left)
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

/-- Vertical stacking of zero matrices equals a zero matrix. -/
theorem vcatMat_zeroMat (p q N : PTm n) :
    Γ ⊢[PRAAx] matEq (vcatMat (zeroMat p N) (zeroMat q N) p q N) (zeroMat (p + q) N) (p + q) N := by
  have split := matMul_vcat_left (Γ := Γ) (zeroMat p zero) (zeroMat q zero) (zeroMat zero N) p q zero N
  have both := matEq_vcatMat (matMul_zero_right (Γ := Γ) p zero N (zeroMat p zero))
    (matMul_zero_right q zero N (zeroMat q zero))
  exact matEq_trans (matEq_symm (matEq_trans split both)) (matMul_zero_right _ _ _ _)

/-- Horizontal concatenation of zero matrices equals a zero matrix. -/
theorem hcatMat_zeroMat (M p q : PTm n) :
    Γ ⊢[PRAAx] matEq (hcatMat (zeroMat M p) (zeroMat M q) M p q) (zeroMat M (p + q)) M (p + q) := by
  have split := matMul_hcat_right (Γ := Γ) (zeroMat M zero) (zeroMat zero p) (zeroMat zero q) M zero p q
  have both := matEq_hcatMat (matMul_zero_left (Γ := Γ) M zero p (zeroMat zero p))
    (matMul_zero_left M zero q (zeroMat zero q))
  exact matEq_trans (matEq_symm (matEq_trans split both)) (matMul_zero_left _ _ _ _)

/-- Block-diagonal assembly of zero matrices equals a zero matrix. -/
theorem blockDiagMat_zeroMat (p q : PTm n) :
    Γ ⊢[PRAAx] matEq (blockDiagMat (zeroMat p p) (zeroMat q q) p q) (zeroMat (p + q) (p + q)) (p + q) (p + q) :=
  ipra_chain matEq_trans [block_rows (zeroMat p p) (zeroMat q q) p q,
    matEq_vcatMat (hcatMat_zeroMat p p q) (hcatMat_zeroMat q p q), vcatMat_zeroMat p q (p + q)]

def dot (X Y A C m p q r : PTm n) :=
  matAdd (matMul X A m p r) (matMul Y C m q r) m r

ipra_subst dot [subst_matAdd,subst_matMul]

theorem product_row (X Y A B C D m p q r s : PTm n) :
    Γ ⊢[PRAAx] matEq (matMul (hcatMat X Y m p q) (blocks A B C D p q r s) m (p+q) (r+s))
      (hcatMat (dot X Y A C m p q r) (dot X Y B D m p q s) m r s) m (r+s) := by
  have split := interchange (Γ := Γ) A B C D p q r s
  exact matEq_trans (matMul_congr_right _ m (p+q) (r+s) (matEq_symm split))
    (matEq_trans (matMul_hcat_right _ _ _ m (p+q) r s)
      (matEq_hcatMat (matMul_hcat_vcat X Y A C m p q r) (matMul_hcat_vcat X Y B D m p q s)))

/-- A block row acting on a matrix with bottom row `[0 I]`. -/
theorem product_row_upper (A B Y Z P N u c : PTm n) :
    Γ ⊢[PRAAx] matEq
      (matMul (hcatMat A B P N c) (blocks Y Z (zeroMat c u) (identityMat c) N c u c)
        P (N + c) (u + c))
      (hcatMat (matMul A Y P N u) (matAdd (matMul A Z P N c) B P c) P u c) P (u + c) :=
  matEq_trans (product_row A B Y Z (zeroMat c u) (identityMat c) P N c u c)
    (matEq_hcatMat
      (matEq_trans (matAdd_congr_matEq (matEq_refl _ P u) (matMul_zero_right P c u B))
        (matAdd_zero_right _ P u))
      (matAdd_congr_matEq (matEq_refl _ P c) (matMul_id_right B P c)))

/-- Apply a block row to a column with an identity block at its base. -/
theorem product_row_id (A B Z P N c : PTm n) :
    Γ ⊢[PRAAx] matEq (matMul (hcatMat A B P N c) (vcatMat Z (identityMat c) N c c) P (N + c) c)
      (matAdd (matMul A Z P N c) B P c) P c :=
  matEq_trans (matMul_hcat_vcat A B Z (identityMat c) P N c c)
    (matAdd_congr_matEq (matEq_refl _ P c) (matMul_id_right B P c))

/-- Extend an arbitrary rectangular row map by the identity on `c` more rows. -/
def extendRows (E P Q c : PTm n) :=
  blocks E (zeroMat P c) (zeroMat c Q) (identityMat c) P c Q c

ipra_subst extendRows [subst_blocks, subst_zeroMat, subst_identityMat]

theorem integralRect_extendRows {p E P Q : PTm n} (c : PTm n)
    (hp : Γ ⊢[PRAAx] prime p) (h : Γ ⊢[PRAAx] integralRect p E P Q) :
    Γ ⊢[PRAAx] integralRect p (extendRows E P Q c) (P + c) (Q + c) :=
  integralRect_vcatMat p _ _ P c (Q + c)
    (integralRect_hcatMat p _ _ P Q c h (integralRect_zeroMat p P c hp))
    (integralRect_hcatMat p _ _ c Q c (integralRect_zeroMat p c Q hp) (integralRect_identityMat p c hp))

theorem extendRows_vcat {E A D P Q N : PTm n} (B c : PTm n)
    (h : Γ ⊢[PRAAx] matEq (matMul E A P Q N) D P N) :
    Γ ⊢[PRAAx] matEq (matMul (extendRows E P Q c) (vcatMat A B Q c N) (P + c) (Q + c) N)
      (vcatMat D B P c N) (P + c) N :=
  matEq_trans (matMul_vcat_left (hcatMat E (zeroMat P c) P Q c)
    (lower Q c) (vcatMat A B Q c N) P c (Q + c) N)
    (matEq_vcatMat (ipra_chain matEq_trans [matMul_hcat_vcat E (zeroMat P c) A B P Q c N,
      matAdd_congr_matEq h (matMul_zero_left P c N B), matAdd_zero_right D P N]) (bot A B Q c N))

/-- Congruence of `dot X Y A C m p q r` in all four matrix arguments. -/
theorem matEq_dot {X X' Y Y' A A' C C' m p q r : PTm n}
    (hX : Γ ⊢[PRAAx] matEq X X' m p) (hY : Γ ⊢[PRAAx] matEq Y Y' m q)
    (hA : Γ ⊢[PRAAx] matEq A A' p r) (hC : Γ ⊢[PRAAx] matEq C C' q r) :
    Γ ⊢[PRAAx] matEq (dot X Y A C m p q r) (dot X' Y' A' C' m p q r) m r :=
  matAdd_congr_matEq (matEq_matMul hX hA) (matEq_matMul hY hC)

#print axioms product_row
#print axioms product_row_upper
#print axioms product_row_id
#print axioms integralRect_extendRows
#print axioms extendRows_vcat
#print axioms matEq_dot
#print axioms hcatMat_zeroMat
#print axioms vcatMat_zeroMat
#print axioms blockDiagMat_zeroMat
#print axioms matEq_blocks
#print axioms matEq_blocks_subMat
#print axioms identity_blocks
#print axioms top
#print axioms bot
#print axioms block_rows
#print axioms interchange

end LeanProofs.IPRA.Analysis.RationalBlockPartitions
