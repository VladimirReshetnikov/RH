import IPRADerivations.Analysis.LinearAlgebra.Local.RationalFirstBlock
import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalBlockIdentity

/-! # Inclusion of the first block and its left inverse -/

set_option autoImplicit false
set_option maxRecDepth 14000
set_option maxHeartbeats 1000000

namespace LeanProofs.IPRA.Analysis.RationalFirstBlock

open_ipra
open GaussianRationalRowIndependence (transpose_lookup)
open RationalBlockProjection (singleton_identity)
open RationalDivision (rationalEq_of_eq)
open RationalIntegralBlocks (integerRect subst_integerRect integer_identity integer_kron)
open RationalKroneckerProduct (matKron subst_matKron matMul_matKron matKron_congr_matEq)
open RationalLatticeBox (stdRow integer_column)
open RationalMatrixAlgebra
open RationalMetricGraph (kron_one_left)
open RationalStarAlgebraTraceForm (stdCol subst_stdCol stdCol_diag colOfMat_at matMul_stdCol)

variable {k : ℕ} {Γ : List (Fm PTm k)} {n d h : PTm k}

def inclusion (n h : PTm k) := matKron (stdCol n zero) (identityMat h) n one h h

ipra_subst inclusion [subst_matKron,subst_stdCol,subst_identityMat]

theorem inclusion_integer (hn : Γ ⊢[PRAAx] le one n) (dim : Γ ⊢[PRAAx] d ≐ n * h) :
    Γ ⊢[PRAAx] integerRect (inclusion n h) d h := by
  have col := integer_kron (integer_column (j := zero) (integer_identity n) hn) (integer_identity h)
  ipra_rw [one_mul h] at col using [subst_integerRect]
  ipra_rw [dim] using [subst_integerRect]
  exact col

theorem inclusion_action (B : PTm k) (dim : Γ ⊢[PRAAx] d ≐ n * h) :
    Γ ⊢[PRAAx] matEq (matMul (matKron (identityMat n) B n n h h) (inclusion n h) d d h)
      (matMul (inclusion n h) B d h h) d h := by
  have eq := block_action (Γ := Γ) (stdCol n zero) B n one h
  ipra_rw [one_mul h] at eq using [subst_matEq,subst_matMul]
  ipra_rw [dim] using [subst_matEq,subst_matMul]
  exact matEq_trans eq (matMul_congr_right (inclusion n h) (n*h) h h (kron_one_left B h h))

theorem standard_pair {i : PTm k} (hi : Γ ⊢[PRAAx] lt i n) :
    Γ ⊢[PRAAx] matEq (matMul (stdRow n i) (stdCol n i) one n one) (identityMat one) one one := by
  have z : Γ ⊢[PRAAx] lt zero one := le_refl one
  refine matEq_trans (matMul_stdCol (stdRow n i) one n i hi) (singleton_identity (rationalEq_of_eq ?_))
  exact (colOfMat_at (stdRow n i) i one zero z).eqTrans
    ((transpose_lookup (stdCol n i) n one zero i z hi).eqTrans (stdCol_diag n i i hi hi (.eqRefl _)))

theorem projection_inclusion (hn : Γ ⊢[PRAAx] le one n) (dim : Γ ⊢[PRAAx] d ≐ n * h) :
    Γ ⊢[PRAAx] matEq (matMul (projection n h) (inclusion n h) h d h) (identityMat h) h h := by
  have eq := matEq_trans
    (matMul_matKron (stdRow n zero) (identityMat h) (stdCol n zero) (identityMat h) one n one h h h)
    (matKron_congr_matEq (standard_pair (i := zero) hn) (matMul_id_left (identityMat h) h h))
  ipra_rw [one_mul h] at eq using [subst_matEq,subst_matMul]
  ipra_rw [dim] using [subst_matEq,subst_matMul]
  exact matEq_trans eq (kron_one_left (identityMat h) h h)

#print axioms subst_inclusion
#print axioms inclusion_integer
#print axioms inclusion_action
#print axioms standard_pair
#print axioms projection_inclusion

end LeanProofs.IPRA.Analysis.RationalFirstBlock
