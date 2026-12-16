import IPRADerivations.Analysis.LinearAlgebra.Local.RationalSaturation
import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalBlockPartitions
import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalSquareInverse

/-! # A primitive integral basis for the graph of a rational map

Saturate the columns of [I; B]. Their upper block S is invertible
over the rationals, and the lower block is B S. The reader of the
saturated basis gives an integral left inverse of the stack. -/

set_option autoImplicit false

namespace LeanProofs.IPRA.Analysis.RationalGraphColumns

open_ipra
open RationalBlockMatrices (vcatMat subst_vcatMat)
open RationalBlockPartitions (upper lower subst_upper subst_lower top bot split_rows)
open RationalDeterminantPrimeIntegral (integerMatrix)
open RationalIndependentColumns (right_of_equal_width)
open RationalIntegralBlocks (integerRect integer_mul integer_hcat integer_identity integer_zero)
open RationalMatrixAlgebra
open RationalMetricPairing (nonzero_det_of_left_inverse)
open RationalPrimeValuation (nonzero)
open RationalScalarDeterminantGaussianEmbedding (determinant)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def graph (B q p : PTm n) := vcatMat (identityMat p) B p q p
def columns (B q p : PTm n) := RationalSaturation.basis (graph B q p) (p+q) p
def D (B q p : PTm n) := RationalSaturation.reader (graph B q p) (p+q) p
def S (B q p : PTm n) := matMul (upper p q) (columns B q p) p (p+q) p
def Y (B q p : PTm n) := matMul (lower p q) (columns B q p) q (p+q) p

ipra_subst graph [subst_vcatMat,subst_identityMat]
ipra_subst columns [RationalSaturation.subst_basis,subst_graph]
ipra_subst D [RationalSaturation.subst_reader,subst_graph]
ipra_subst S [subst_matMul,subst_upper,subst_columns]
ipra_subst Y [subst_matMul,subst_lower,subst_columns]

private theorem blocks {B K T q p : PTm n}
    (back : Γ ⊢[PRAAx] matEq (matMul K T (p+q) p p) (graph B q p) (p+q) p) :
    let U := matMul (upper p q) K p (p+q) p
    let V := matMul (lower p q) K q (p+q) p
    Γ ⊢[PRAAx] matEq (matMul B U q p p) V q p ⋏ nonzero (determinant U p) := by
  intro U V
  have ut := matEq_trans (matMul_assoc (upper p q) K T p (p+q) p p)
    (matEq_trans (matMul_congr_right _ p (p+q) p back) (top _ B p q p))
  have tu := right_of_equal_width (.eqRefl _) ut
  have vt := matEq_trans (matMul_assoc (lower p q) K T q (p+q) p p)
    (matEq_trans (matMul_congr_right _ q (p+q) p back) (bot _ B p q p))
  refine .andI ?_ (nonzero_det_of_left_inverse T U p tu)
  exact matEq_trans (matMul_congr_left U q p p (matEq_symm vt))
    (matEq_trans (matMul_assoc V T U q p p p)
      (matEq_trans (matMul_congr_right V q p p tu) (matMul_id_right V q p)))

theorem spec (B q p : PTm n) :
    Γ ⊢[PRAAx] integerMatrix (S B q p) p ⋏ integerRect (Y B q p) q p ⋏
      integerRect (D B q p) p (p+q) ⋏
      matEq (matMul (D B q p) (vcatMat (S B q p) (Y B q p) p q p) p (p+q) p) (identityMat p) p p ⋏
      matEq (matMul B (S B q p) q p p) (Y B q p) q p ⋏ nonzero (determinant (S B q p) p) := by
  have sat := RationalSaturation.saturated (top (Γ := Γ) (identityMat p) B p q p)
  ipra_rcases sat as ⟨ik,id,inv,back,_⟩
  have is := integer_mul (integer_hcat (integer_identity p) (integer_zero p q)) ik
  have iy := integer_mul (integer_hcat (integer_zero q p) (integer_identity q)) ik
  refine .andI is (.andI iy (.andI id (.andI ?_ (blocks back))))
  exact matEq_trans (matMul_congr_right _ p (p+q) p (matEq_symm (split_rows _ p q p))) inv

#print axioms spec

end LeanProofs.IPRA.Analysis.RationalGraphColumns
