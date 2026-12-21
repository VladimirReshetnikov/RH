import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalMatrixTranspose
import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalMatrixDistributivity
import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalBlockPartitions

/-! # Products, sums and transposes of rectangular block matrices -/

set_option autoImplicit false
set_option maxHeartbeats 490000

namespace LeanProofs.IPRA.Analysis.RationalBlockPartitions

open_ipra
open RationalBlockMatrices (blockDiagMat hcatMat vcatMat)
open RationalBlockTriangular (matEq_hcatMat matEq_vcatMat matMul_vcat_left
  matAdd zeroMat blockLowerTri matAdd_congr_matEq matAdd_zero_right matMul_zero_left
  transpose_vcatMat transpose_hcatMat)
open GaussianRationalRowIndependence (transpose)
open RationalMatrixTranspose (matEq_of_transpose)
open RationalMatrixDistributivity (transpose_matAdd)
open RationalLocalLattice (matMul_hcat_right matMul_hcat_blockDiag)
open RationalMatrixAlgebra

variable {n : ℕ} {Γ : List (Fm PTm n)}

/-- Product of two `2 × 2` block matrices `blocks X Y Z W * blocks A B C D`. -/
theorem blocks_mul_blocks (X Y Z W A B C D p q r s u v : PTm n) :
    Γ ⊢[PRAAx] matEq (matMul (blocks X Y Z W p q r s) (blocks A B C D r s u v) (p + q) (r + s) (u + v))
      (blocks (dot X Y A C p r s u) (dot X Y B D p r s v)
        (dot Z W A C q r s u) (dot Z W B D q r s v) p q u v)
      (p + q) (u + v) :=
  matEq_trans (matMul_vcat_left _ _ _ p q (r+s) (u+v))
    (matEq_vcatMat (product_row X Y A B C D p r s u v) (product_row Z W A B C D q r s u v))

/-- Right multiplication by a block diagonal acts independently on each block column. -/
theorem blocks_mul_diag (A B C D U V p q r s : PTm n) :
    Γ ⊢[PRAAx] matEq (matMul (blocks A B C D p q r s) (blockDiagMat U V r s) (p+q) (r+s) (r+s))
      (blocks (matMul A U p r r) (matMul B V p s s)
        (matMul C U q r r) (matMul D V q s s) p q r s) (p+q) (r+s) :=
  matEq_trans (matMul_vcat_left _ _ (blockDiagMat U V r s) p q (r+s) (r+s))
    (matEq_vcatMat (matMul_hcat_blockDiag A B U V p r s) (matMul_hcat_blockDiag C D U V q r s))

/-- Multiply the top row by `X` and add `Y` times the original top row to the bottom row. -/
theorem lower_id_mul_blocks (X Y A B C D p q r s : PTm n) :
    Γ ⊢[PRAAx] matEq (matMul (blockLowerTri X Y (identityMat q) p q)
      (blocks A B C D p q r s) (p+q) (p+q) (r+s))
      (blocks (matMul X A p p r) (matMul X B p p s)
        (matAdd (matMul Y A q p r) C q r) (matAdd (matMul Y B q p s) D q s) p q r s) (p+q) (r+s) := by
  have first (U V t : PTm n) : Γ ⊢[PRAAx] matEq (dot X (zeroMat p q) U V p p q t)
      (matMul X U p p t) p t :=
    matEq_trans (matAdd_congr_matEq (matEq_refl _ p t) (matMul_zero_left p q t V))
      (matAdd_zero_right _ p t)
  have second (U V t : PTm n) : Γ ⊢[PRAAx] matEq (dot Y (identityMat q) U V q p q t)
      (matAdd (matMul Y U q p t) V q t) q t :=
    matAdd_congr_matEq (matEq_refl _ q t) (matMul_id_left V q t)
  exact matEq_trans (blocks_mul_blocks X (zeroMat p q) Y (identityMat q) A B C D p q p q r s)
    (matEq_blocks (first A C r) (first B D s) (second A C r) (second B D s))

/-- Distributivity of `matAdd` over `hcatMat`. -/
theorem matAdd_hcatMat (A1 A2 B1 B2 M u c : PTm n) :
    Γ ⊢[PRAAx] matEq (matAdd (hcatMat A1 A2 M u c) (hcatMat B1 B2 M u c) M (u + c))
      (hcatMat (matAdd A1 B1 M u) (matAdd A2 B2 M c) M u c) M (u + c) :=
  RationalLocalDefect.matEq_matAdd_hcat A1 A2 B1 B2 M u c

/-- Distributivity of `matAdd` over `vcatMat`. -/
theorem matAdd_vcatMat (A1 A2 B1 B2 p q N : PTm n) :
    Γ ⊢[PRAAx] matEq (matAdd (vcatMat A1 A2 p q N) (vcatMat B1 B2 p q N) (p + q) N)
      (vcatMat (matAdd A1 B1 p N) (matAdd A2 B2 q N) p q N) (p + q) N := by
  have left := ipra_chain matEq_trans [transpose_matAdd (Γ := Γ) _ _ (p+q) N,
    matAdd_congr_matEq (transpose_vcatMat A1 A2 p q N) (transpose_vcatMat B1 B2 p q N),
    matAdd_hcatMat _ _ _ _ N p q]
  have right := matEq_trans (transpose_vcatMat (Γ := Γ) _ _ p q N)
    (matEq_hcatMat (transpose_matAdd A1 B1 p N) (transpose_matAdd A2 B2 q N))
  exact matEq_of_transpose (matEq_trans left (matEq_symm right))

/-- Distributivity of `matAdd` over `blocks`. -/
theorem blocks_add_blocks (A1 B1 C1 D1 A2 B2 C2 D2 p q r s : PTm n) :
    Γ ⊢[PRAAx] matEq (matAdd (blocks A1 B1 C1 D1 p q r s) (blocks A2 B2 C2 D2 p q r s) (p + q) (r + s))
      (blocks (matAdd A1 A2 p r) (matAdd B1 B2 p s) (matAdd C1 C2 q r) (matAdd D1 D2 q s) p q r s)
      (p + q) (r + s) :=
  matEq_trans (matAdd_vcatMat _ _ _ _ p q (r + s))
    (matEq_vcatMat (matAdd_hcatMat A1 B1 A2 B2 p r s) (matAdd_hcatMat C1 D1 C2 D2 q r s))

/-- Multiplying a vertical stack by a horizontal stack yields a `2 × 2` block matrix. -/
theorem matMul_vcat_hcat_blocks (A B C D p q m r s : PTm n) :
    Γ ⊢[PRAAx] matEq (matMul (vcatMat A B p q m) (hcatMat C D m r s) (p + q) m (r + s))
      (blocks (matMul A C p m r) (matMul A D p m s) (matMul B C q m r) (matMul B D q m s) p q r s)
      (p + q) (r + s) :=
  matEq_trans (matMul_vcat_left A B (hcatMat C D m r s) p q m (r + s))
    (matEq_vcatMat (matMul_hcat_right A C D p m r s) (matMul_hcat_right B C D q m r s))

/-- Transpose of a `2 × 2` block matrix. -/
theorem transpose_blocks (A B C D p q r s : PTm n) :
    Γ ⊢[PRAAx] matEq (transpose (blocks A B C D p q r s) (p + q) (r + s))
      (blocks (transpose A p r) (transpose C q r) (transpose B p s) (transpose D q s) r s p q)
      (r + s) (p + q) :=
  ipra_chain matEq_trans [transpose_vcatMat _ _ p q (r + s),
    matEq_hcatMat (transpose_hcatMat A B p r s) (transpose_hcatMat C D q r s),
    interchange (transpose A p r) (transpose C q r) (transpose B p s) (transpose D q s) r s p q]

theorem product_inverse (X Y Z W A B C D p q r s : PTm n)
    (tl : Γ ⊢[PRAAx] matEq (dot X Y A C p r s p) (identityMat p) p p)
    (tr : Γ ⊢[PRAAx] matEq (dot X Y B D p r s q) (zeroMat p q) p q)
    (bl : Γ ⊢[PRAAx] matEq (dot Z W A C q r s p) (zeroMat q p) q p)
    (br : Γ ⊢[PRAAx] matEq (dot Z W B D q r s q) (identityMat q) q q) :
    Γ ⊢[PRAAx] matEq (matMul (blocks X Y Z W p q r s) (blocks A B C D r s p q)
      (p+q) (r+s) (p+q)) (identityMat (p+q)) (p+q) (p+q) :=
  ipra_chain matEq_trans [blocks_mul_blocks X Y Z W A B C D p q r s p q,
    matEq_blocks tl tr bl br, matEq_symm (identity_blocks p q)]

open LeanProofs.IPRA.AnalyticNumberTheory.Primes (prime)
open RationalBlockMatrices (blockDiagMat_mul integralRect_blockDiagMat subMat subst_subMat)
open RationalBlockTriangular (matEq_blockDiagMat)
open RationalLocalDefect
  (matEq_identityMat_blockDiag matEq_hcat_subMat matEq_subMat matEq_subMat_hcat_left)

private theorem blockDiag_inverse {A A' B B' a b : PTm n}
    (hA : Γ ⊢[PRAAx] matEq (matMul A A' a a a) (identityMat a) a a)
    (hB : Γ ⊢[PRAAx] matEq (matMul B B' b b b) (identityMat b) b b) :
    Γ ⊢[PRAAx] matEq (matMul (blockDiagMat A B a b) (blockDiagMat A' B' a b) (a + b) (a + b) (a + b))
      (identityMat (a + b)) (a + b) (a + b) :=
  ipra_chain matEq_trans [blockDiagMat_mul A B A' B' a b, matEq_blockDiagMat hA hB,
    matEq_symm (matEq_identityMat_blockDiag a b)]

/-- A direct sum of two unimodular matrices is unimodular with the direct sum inverse. -/
theorem unimodular_blockDiag {p A A' B B' a b : PTm n}
    (hp : Γ ⊢[PRAAx] prime p) (hA : Γ ⊢[PRAAx] unimodular p A A' a) (hB : Γ ⊢[PRAAx] unimodular p B B' b) :
    Γ ⊢[PRAAx] unimodular p (blockDiagMat A B a b) (blockDiagMat A' B' a b) (a + b) := by
  unfold unimodular at hA hB
  ipra_rcases hA as ⟨iA, iA', lA, rA⟩
  ipra_rcases hB as ⟨iB, iB', lB, rB⟩
  exact .andI (integralRect_blockDiagMat p A B a b hp iA iB)
    (.andI (integralRect_blockDiagMat p A' B' a b hp iA' iB')
      (.andI (blockDiag_inverse lA lB) (blockDiag_inverse rA rB)))

/-- The first columns of a product with a block diagonal matrix use just the first block. -/
theorem first_cols_mul_blockDiag (X A B M a b : PTm n) {N : PTm n} (e : Γ ⊢[PRAAx] a + b ≐ N) :
    Γ ⊢[PRAAx] matEq (subMat (matMul X (blockDiagMat A B a b) M N N) zero zero M a)
      (matMul (subMat X zero zero M a) A M a a) M a := by
  ipra_rw [e.eqSymm] using [subst_matEq, subst_subMat, subst_matMul]
  have hm := le_congr (zero_add M).eqSymm (.eqRefl M) (le_refl (Γ := Γ) M)
  have ha := le_congr (zero_add a).eqSymm (.eqRefl _) (le_add_right (Γ := Γ) a b)
  have split := matMul_congr_left (blockDiagMat A B a b) M (a + b) (a + b)
    (matEq_hcat_subMat (Γ := Γ) X M a b)
  have product := matEq_trans split (RationalLocalLattice.matMul_hcat_blockDiag _ _ A B M a b)
  exact matEq_trans (matEq_subMat hm ha product) (matEq_subMat_hcat_left _ _ M a b)

#print axioms unimodular_blockDiag
#print axioms first_cols_mul_blockDiag

#print axioms blocks_mul_blocks
#print axioms blocks_mul_diag
#print axioms lower_id_mul_blocks
#print axioms blocks_add_blocks
#print axioms transpose_blocks
#print axioms product_inverse

end LeanProofs.IPRA.Analysis.RationalBlockPartitions
