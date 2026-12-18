import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalIdempotentTrace
import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalIdentityMetric
import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalKroneckerProduct
import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalSelectedFactorization

/-! # Rank of a rational Kronecker product

The tensor of two inner inverses is an inner inverse. Reading the
rank by the trace of the corresponding retraction allows unrelated
positive definite metrics on both factors and on the product. -/

set_option autoImplicit false
set_option maxHeartbeats 800000
set_option maxRecDepth 11000

namespace LeanProofs.IPRA.Analysis.RationalIndependentColumns

open_ipra
open GaussianRationalSyntheticBounds (natCode_multiply)
open RationalAlgebra (multiply_congr)
open RationalDivision (rationalEq_of_eq)
open RationalIdentityMetric (sym pivots)
open RationalKroneckerProduct (matKron matMul_matKron matKron_congr_matEq matTrace_matKron)
open RationalMatrixAlgebra
open RationalMatrixTraceAndProjectors (matTrace_mul_cyclic matTrace_id matTrace_congr_matEq)
open RationalOrthogonalBasis (natCode_inj)
open RationalSymmetricFactorization (symmetric positivePivots)

variable {n : ℕ} {Γ : List (Fm PTm n)} {G H T A B X Y m k d f : PTm n}

def innerInverse (G A m k : PTm n) :=
  let r := selectedRank G A m k
  matMul (columnSelector G A m k r) (reader G A m k r) k r m

theorem inner_inverse (A k : PTm n)
    (gs : Γ ⊢[PRAAx] symmetric G m) (gp : Γ ⊢[PRAAx] positivePivots G m) :
    Γ ⊢[PRAAx] matEq (matMul (matMul A (innerInverse G A m k) m k m) A m m k) A m k := by
  let r := selectedRank G A m k
  let S := columnSelector G A m k r
  let L := reader G A m k r
  have sel := selected_factorization G A m k gs gp
  exact matEq_trans (matMul_congr_left A m m k (matEq_symm (matMul_assoc A S L m k r m)))
    (matEq_trans (matMul_assoc _ L A m r m k)
      (matEq_trans (matMul_congr_left _ m r k sel.andE₁) sel.andE₂.andE₁))

theorem kron_retraction
    (a : Γ ⊢[PRAAx] matEq (matMul (matMul A X m k m) A m m k) A m k)
    (b : Γ ⊢[PRAAx] matEq (matMul (matMul B Y d f d) B d d f) B d f) :
    let W := matKron A B m k d f
    let Z := matKron X Y k m f d
    Γ ⊢[PRAAx] matEq (matMul (matMul W Z (m*d) (k*f) (m*d)) W (m*d) (m*d) (k*f))
      W (m*d) (k*f) := by
  intro W Z
  exact matEq_trans (matMul_congr_left W _ _ _ (matMul_matKron A B X Y m k m d f d))
    (matEq_trans (matMul_matKron _ _ A B m m k d d f) (matKron_congr_matEq a b))

theorem rank_kron (A B k f : PTm n)
    (gs : Γ ⊢[PRAAx] symmetric G m) (gp : Γ ⊢[PRAAx] positivePivots G m)
    (hs : Γ ⊢[PRAAx] symmetric H d) (hp : Γ ⊢[PRAAx] positivePivots H d)
    (ts : Γ ⊢[PRAAx] symmetric T (m*d)) (tp : Γ ⊢[PRAAx] positivePivots T (m*d)) :
    Γ ⊢[PRAAx] selectedRank T (matKron A B m k d f) (m*d) (k*f) ≐
      selectedRank G A m k * selectedRank H B d f := by
  let X := innerInverse G A m k
  let Y := innerInverse H B d f
  have a := inner_inverse A k gs gp
  have b := inner_inverse B f hs hp
  have tr := trace_of_retraction _ _ _ _ _ ts tp (kron_retraction a b)
  refine natCode_inj (rationalEq_of_eq (tr.eqSymm.eqTrans ?_))
  refine (matTrace_congr_matEq (matMul_matKron A B X Y m k m d f d)).eqTrans ?_
  refine (matTrace_matKron _ _ m d).eqTrans ?_
  exact (multiply_congr (trace_of_retraction _ _ _ _ _ gs gp a)
    (trace_of_retraction _ _ _ _ _ hs hp b)).eqTrans (natCode_multiply _ _)

theorem rank_identity (m : PTm n) :
    Γ ⊢[PRAAx] selectedRank (identityMat m) (identityMat m) m m ≐ m := by
  have tr := idempotent_trace _ _ m (sym (Γ := Γ) m) (pivots m)
    (matMul_id_left (identityMat m) m m)
  exact natCode_inj (rationalEq_of_eq (tr.eqSymm.eqTrans (matTrace_id _)))

#print axioms inner_inverse
#print axioms kron_retraction
#print axioms rank_kron
#print axioms rank_identity

end LeanProofs.IPRA.Analysis.RationalIndependentColumns
