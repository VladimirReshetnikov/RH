import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalTraceTensorLine
import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalRowObservation

/-! # Reading any block of a rational row -/

set_option autoImplicit false
set_option maxRecDepth 14000
set_option maxHeartbeats 1000000

namespace LeanProofs.IPRA.Analysis.RationalFirstBlock

open_ipra
open GaussianPolynomialDeterminantTerms (cell)
open RationalArgmin (rationalEq rationalEq_congr)
open RationalKroneckerProduct (matKron subst_matKron)
open RationalMatrixAlgebra
open RationalMetricGraph (line_vector tensor_standard)
open RationalStarAlgebraTraceForm (stdCol subst_stdCol matMul_stdCol colOfMat_at)

variable {m : ℕ} {Γ : List (Fm PTm m)}

/-- Inclusion of summand s among n blocks of width h. -/
def block (n h s : PTm m) := matKron (stdCol n s) (identityMat h) n one h h

ipra_subst block {k} [subst_matKron,subst_stdCol,subst_identityMat]

theorem block_bound {n h d s k : PTm m} (hs : Γ ⊢[PRAAx] lt s n)
    (dim : Γ ⊢[PRAAx] d ≐ n*h) (hk : Γ ⊢[PRAAx] lt k h) :
    Γ ⊢[PRAAx] lt (s*h+k) d :=
  lt_congr (.eqRefl _) dim.eqSymm (Order.mul_add_lt_mul hs hk)

theorem block_standard {n h d s k : PTm m} (hs : Γ ⊢[PRAAx] lt s n)
    (dim : Γ ⊢[PRAAx] d ≐ n*h) (hk : Γ ⊢[PRAAx] lt k h) :
    Γ ⊢[PRAAx] matEq (matMul (block n h s) (stdCol h k) d h one)
      (stdCol d (s*h+k)) d one := by
  have hh := Common.pos_of_one_le (le_trans (Common.one_le_succ k) hk)
  have qr := div_mod_unique_at hh (congrAdd (mul_comm s h) (.eqRefl k)) hk
  have col := tensor_standard (Order.mul_add_lt_mul hs hk)
  ipra_rw [qr.andE₁,qr.andE₂] at col using [subst_matEq,subst_matKron,subst_stdCol]
  ipra_rw [dim] using [subst_matEq,subst_matMul,subst_stdCol]
  exact matEq_trans (line_vector (stdCol n s) (stdCol h k) n h) col

theorem read_block (R : PTm m) {n h d s k : PTm m} (hs : Γ ⊢[PRAAx] lt s n)
    (dim : Γ ⊢[PRAAx] d ≐ n*h) (hk : Γ ⊢[PRAAx] lt k h) :
    Γ ⊢[PRAAx] rationalEq (RationalRowObservation.read R (block n h s) d h k)
      (cell R zero (s*h+k)) := by
  have cols := ipra_chain matEq_trans [
    matEq_symm (matMul_stdCol (matMul R (block n h s) one d h) one h k hk),
    matMul_assoc R (block n h s) (stdCol h k) one d h one,
    matMul_congr_right R one d one (block_standard hs dim hk),
    matMul_stdCol R one d (s*h+k) (block_bound hs dim hk)]
  have hz : Γ ⊢[PRAAx] lt zero one := le_refl one
  exact rationalEq_congr (colOfMat_at (matMul R (block n h s) one d h) k one zero hz)
    (colOfMat_at R (s*h+k) one zero hz) (matEq_at cols hz hz)

#print axioms subst_block
#print axioms block_bound
#print axioms block_standard
#print axioms read_block

end LeanProofs.IPRA.Analysis.RationalFirstBlock
