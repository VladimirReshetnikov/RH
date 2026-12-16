import IPRADerivations.Analysis.LinearAlgebra.Local.RationalLatticePreimage

/-! # Integral coordinates in a lattice preimage

The stack of a solution T, Z of X T = A Z lies in the graph of A⁻¹ X.
The integral reader of the saturated graph recovers coordinates for
both blocks at once. -/

set_option autoImplicit false

namespace LeanProofs.IPRA.Analysis.RationalLatticePreimage

open_ipra
open RationalBlockMatrices (vcatMat subst_vcatMat)
open RationalBlockPartitions (upper lower top bot)
open RationalBlockTriangular (matMul_vcat_left matEq_vcatMat)
open RationalGraphColumns (columns graph subst_D subst_S subst_Y)
open RationalIntegralBlocks (integerRect integer_mul integer_vcat)
open RationalMatrixAlgebra
open RationalPositiveDefiniteInverse (ratInv subst_ratInv ratInv_mul_left)
open RationalPrimeValuation (nonzero)
open RationalScalarDeterminantGaussianEmbedding (determinant)

variable {n : ℕ} {Γ : List (Fm PTm n)}
variable {A X T Z q p k : PTm n}

def coefficients (A X T Z q p k : PTm n) :=
  matMul (RationalGraphColumns.D (matMul (ratInv A q) X q q p) q p) (vcatMat T Z p q k) p (p+q) k

ipra_subst basis [subst_S,subst_matMul,subst_ratInv]
ipra_subst quotient [subst_Y,subst_matMul,subst_ratInv]
ipra_subst coefficients [subst_matMul,subst_D,subst_ratInv,subst_vcatMat]

theorem graph_coordinates {B : PTm n}
    (it : Γ ⊢[PRAAx] integerRect T p k) (iz : Γ ⊢[PRAAx] integerRect Z q k)
    (eq : Γ ⊢[PRAAx] matEq (matMul B T q p k) Z q k) :
    let C := matMul (RationalGraphColumns.D B q p) (vcatMat T Z p q k) p (p+q) k
    Γ ⊢[PRAAx] integerRect C p k ⋏
      matEq (matMul (columns B q p) C (p+q) p k) (vcatMat T Z p q k) (p+q) k := by
  let F := graph B q p
  let K := columns B q p
  let R := RationalGraphColumns.D B q p
  have h := RationalSaturation.saturated (top (Γ := Γ) (identityMat p) B p q p)
  have back := h.andE₂.andE₂.andE₂.andE₁
  have image := matEq_trans (matMul_vcat_left (identityMat p) B T p q p k)
    (matEq_vcatMat (matMul_id_left T p k) eq)
  refine .andI (integer_mul h.andE₂.andE₁ (integer_vcat it iz)) ?_
  refine matEq_trans (matMul_congr_right K (p+q) p k
    (matMul_congr_right R p (p+q) k (matEq_symm image))) ?_
  refine matEq_trans (matMul_congr_right K (p+q) p k (matEq_symm (matMul_assoc R F T p (p+q) p k))) ?_
  exact matEq_trans (matEq_symm (matMul_assoc K _ T (p+q) p p k))
    (matEq_trans (matMul_congr_left T (p+q) p k back) image)

theorem recover
    (it : Γ ⊢[PRAAx] integerRect T p k) (iz : Γ ⊢[PRAAx] integerRect Z q k)
    (eq : Γ ⊢[PRAAx] matEq (matMul X T q p k) (matMul A Z q q k) q k)
    (na : Γ ⊢[PRAAx] nonzero (determinant A q)) :
    let C := coefficients A X T Z q p k
    Γ ⊢[PRAAx] integerRect C p k ⋏ matEq (matMul (basis A X q p) C p p k) T p k ⋏
      matEq (matMul (quotient A X q p) C q p k) Z q k := by
  intro C
  let L := ratInv A q
  have bt := matEq_trans (matMul_assoc L X T q q p k)
    (matEq_trans (matMul_congr_right L q q k eq) (matEq_trans (matEq_symm (matMul_assoc L A Z q q q k))
      (matEq_trans (matMul_congr_left Z q q k (ratInv_mul_left A q na)) (matMul_id_left Z q k))))
  have h := graph_coordinates it iz bt
  refine .andI h.andE₁ (.andI ?_ ?_)
  · exact matEq_trans (matMul_assoc (upper p q) _ C p (p+q) p k)
      (matEq_trans (matMul_congr_right _ p (p+q) k h.andE₂) (top T Z p q k))
  exact matEq_trans (matMul_assoc (lower p q) _ C q (p+q) p k)
    (matEq_trans (matMul_congr_right _ q (p+q) k h.andE₂) (bot T Z p q k))

#print axioms graph_coordinates
#print axioms recover

end LeanProofs.IPRA.Analysis.RationalLatticePreimage
