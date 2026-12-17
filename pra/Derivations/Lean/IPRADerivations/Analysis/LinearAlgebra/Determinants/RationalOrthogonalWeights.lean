import IPRADerivations.Analysis.LinearAlgebra.Determinants.RationalDeterminantTransport
import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalStackVolume
import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalLiftChainExchange

/-! # Determinant weights of orthogonal families

The product of the determinants has square one. Scaling a matrix
by such a weight preserves its Gram matrix for any metric. -/

set_option autoImplicit false

namespace LeanProofs.IPRA.Analysis.RationalDeterminantFamily

open_ipra
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry)
open RationalAlgebra (multiply_congr)
open RationalArgmin (rationalEq subst_rationalEq)
open RationalArithmetic (multiply subst_multiply)
open RationalDivision (multiply_one_right rationalEq_of_eq rationalEq_recode
  rationalEq_symm rationalEq_trans multiply_rationalEq_congr)
open RationalGaussianEmbedding (scalarOne subst_scalarOne)
open RationalLiftChainExchange (metricGram_scale_basis)
open RationalLocalInversion (scaleMat scaleMat_congr_matEq scaleMat_one)
open RationalMatrixAlgebra (matEq subst_matEq matEq_trans identityMat subst_identityMat
  determinant_congr_matEq determinant_identityMat)
open RationalMatrixTraceAndProjectors (metricGram subst_metricGram)
open RationalMetricGraph (gram_square)
open RationalNaturalProducts (multiply_shuffle)
open RationalScalarDeterminantGaussianEmbedding (determinant)

variable {n : ℕ} {Γ : List (Fm PTm n)} {A m N i : PTm n}

/-- A scalar of square one leaves every matrix of inner products unchanged. -/
theorem scale_gram {s H Y J b r : PTm n} (hs : Γ ⊢[PRAAx] rationalEq (multiply s s) scalarOne)
    (hY : Γ ⊢[PRAAx] matEq (metricGram H Y b r) J r r) :
    Γ ⊢[PRAAx] matEq (metricGram H (scaleMat s Y b r) b r) J r r :=
  matEq_trans (metricGram_scale_basis H s Y b r)
    (matEq_trans (scaleMat_congr_matEq hs hY) (scaleMat_one J r r))

def orthogonal (A m N : PTm n) :=
  let d := Syn.shift m
  Fm.all (lt (var 0) (Syn.shift N) ⟶
    matEq (metricGram (identityMat d) (entry (Syn.shift A) (var 0)) d d) (identityMat d) d d)

ipra_subst orthogonal [Syn.shift_subst,Syn.subst_shift,subst_matEq,subst_metricGram,
  subst_identityMat,subst_entry]

theorem orthogonal_at (h : Γ ⊢[PRAAx] orthogonal A m N) (hi : Γ ⊢[PRAAx] lt i N) :
    Γ ⊢[PRAAx] matEq (metricGram (identityMat m) (entry A i) m m) (identityMat m) m m := by
  ipra_elim h at i with [hi] using [orthogonal,subst_matEq,subst_metricGram,subst_identityMat,subst_entry]

theorem det_square (h : Γ ⊢[PRAAx] matEq (metricGram (identityMat m) A m m) (identityMat m) m m) :
    Γ ⊢[PRAAx] rationalEq (multiply (determinant A m) (determinant A m)) scalarOne :=
  rationalEq_trans (rationalEq_symm (gram_square A m))
    (rationalEq_trans (determinant_congr_matEq _ _ m h) (determinant_identityMat m))

theorem weight_square (h : Γ ⊢[PRAAx] orthogonal A m N) :
    Γ ⊢[PRAAx] rationalEq (multiply (weight A m N) (weight A m N)) scalarOne := by
  have one_sq : Γ ⊢[PRAAx] rationalEq (multiply scalarOne scalarOne) scalarOne :=
    rationalEq_trans (rationalEq_of_eq (multiply_one_right _)) (rationalEq_recode _)
  ipra_induct_upto N (trivial) using [subst_rationalEq,subst_multiply,subst_weight,subst_scalarOne]
  · exact rationalEq_trans (rationalEq_of_eq (multiply_congr (weight_zero A m) (weight_zero A m))) one_sq
  · ipra_step [ih,hi] with [h,one_sq] using
      [subst_orthogonal,subst_rationalEq,subst_multiply,subst_weight,subst_scalarOne]
    ipra_scope j sh Δ shifting [A,m]
    have step := weight_succ (Γ := Δ) A' m' j
    refine rationalEq_trans (rationalEq_of_eq ?_) one_sq
    exact (multiply_congr step step).eqTrans ((multiply_shuffle _ _ _ _).eqTrans
      (multiply_rationalEq_congr ih (det_square (orthogonal_at h hi))))

#print axioms scale_gram
#print axioms det_square
#print axioms weight_square

end LeanProofs.IPRA.Analysis.RationalDeterminantFamily
