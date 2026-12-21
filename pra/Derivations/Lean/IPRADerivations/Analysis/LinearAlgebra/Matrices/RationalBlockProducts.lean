import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalMatrixTranspose
import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalMatrixDistributivity
import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalBlockPartitions

/-! # Products, sums and transposes of rectangular block matrices -/

set_option autoImplicit false
set_option maxHeartbeats 490000

namespace LeanProofs.IPRA.Analysis.RationalBlockPartitions

open_ipra
open RationalBlockMatrices (blockDiagMat hcatMat vcatMat)
open RationalBlockTriangular (matEq_hcatMat matEq_vcatMat matMul_hcat_vcat matMul_vcat_left
  matAdd subst_matAdd zeroMat blockLowerTri matAdd_congr_matEq matAdd_zero_right matMul_zero_left
  transpose_vcatMat transpose_hcatMat)
open GaussianRationalRowIndependence (transpose)
open RationalMatrixTranspose (transpose_congr_matEq transpose_transpose)
open RationalMatrixDistributivity (transpose_matAdd)
open RationalLocalLattice (matMul_hcat_right matMul_hcat_blockDiag)
open RationalMatrixAlgebra

variable {n : ℕ} {Γ : List (Fm PTm n)}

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

/-- Congruence of `dot X Y A C m p q r` in all four matrix arguments. -/
theorem matEq_dot {X X' Y Y' A A' C C' m p q r : PTm n}
    (hX : Γ ⊢[PRAAx] matEq X X' m p) (hY : Γ ⊢[PRAAx] matEq Y Y' m q)
    (hA : Γ ⊢[PRAAx] matEq A A' p r) (hC : Γ ⊢[PRAAx] matEq C C' q r) :
    Γ ⊢[PRAAx] matEq (dot X Y A C m p q r) (dot X' Y' A' C' m p q r) m r :=
  matAdd_congr_matEq (matEq_matMul hX hA) (matEq_matMul hY hC)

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
  exact ipra_chain matEq_trans [matEq_symm (transpose_transpose _ (p+q) N),
    transpose_congr_matEq (matEq_trans left (matEq_symm right)), transpose_transpose _ (p+q) N]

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

#print axioms blocks_mul_blocks
#print axioms blocks_mul_diag
#print axioms lower_id_mul_blocks
#print axioms blocks_add_blocks
#print axioms transpose_blocks
#print axioms product_row
#print axioms product_inverse

end LeanProofs.IPRA.Analysis.RationalBlockPartitions
