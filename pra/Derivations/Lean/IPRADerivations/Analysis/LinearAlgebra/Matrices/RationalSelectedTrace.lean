import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalIndependentColumns

/-! # Trace bounds for the rank returned by column selection

A redundant matrix W need not have an invertible Gram matrix.
Use the projector for the accepted columns instead. It fixes every
product W B, allowing a two-moment test without a rank hypothesis. -/

set_option autoImplicit false
set_option maxHeartbeats 1400000
set_option maxRecDepth 6800

namespace LeanProofs.IPRA.Analysis.RationalIndependentColumns

open_ipra
open GaussianRationalSyntheticBounds (natCode)
open RationalArithmetic (multiply)
open RationalArgmin (rationalLE transitive)
open RationalAlgebra (multiply_commutative)
open RationalDivision (positive)
open private cancel_positive_rationalLE from
  IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalMetricTraceInequalities
open private le_of_natCode_le from
  IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalOrthogonalBasis
open RationalDivision (rationalEq_of_eq rationalEq_multiply_congr rationalEq_refl)
open RationalPositiveDefiniteInverse (rationalLE_of_rationalEq)
open RationalSymmetricFactorization (symmetric positivePivots symmetric_positive_nonzero)
open RationalMatrixAlgebra
open RationalMatrixTraceAndProjectors
open RationalMetricTraceInequalities
open RationalOrthogonalBasis (absorbBasis absorbCols_kernel_complement positivePivots_zero subMat_full)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def selectedProjector (G W m k : PTm n) :=
  metricProjector G (absorbBasis G zero W m zero k) m (selectedRank G W m k)

theorem selected_projector (G W m k : PTm n)
    (sym : Γ ⊢[PRAAx] symmetric G m) (piv : Γ ⊢[PRAAx] positivePivots G m) :
    let P := selectedProjector G W m k
    Γ ⊢[PRAAx] orthProjector G P m ⋏
      (matTrace P m ≐ natCode (selectedRank G W m k)) ⋏
      matEq (matMul P W m m k) W m k := by
  intro P
  let V := absorbBasis G zero W m zero k
  let r := selectedRank G W m k
  have data := absorbCols_kernel_complement G zero W m zero k sym piv (positivePivots_zero _)
  have nz := symmetric_positive_nonzero (metricGram G V m r) r
    (metricGram_symmetric G V m r sym) data.andE₁
  have span := data.andE₂.andE₂.andE₂.andE₂.andE₁
  have full := subMat_full (Γ := Γ) W m k
  exact .andI (orthProjector_metricProjector G V m r sym nz)
    (.andI (metricProjector_trace G V m r nz)
      (matEq_trans (matMul_congr_right P m m k (matEq_symm full)) (matEq_trans span full)))

theorem fixes_product {P W m k : PTm n} (B : PTm n)
    (span : Γ ⊢[PRAAx] matEq (matMul P W m m k) W m k) :
    Γ ⊢[PRAAx] matEq (matMul P (matMul W B m k m) m m m) (matMul W B m k m) m m :=
  matEq_trans (matEq_symm (matMul_assoc P W B m m k m)) (matMul_congr_left B m k m span)

theorem selected_trace_square (G W B m k : PTm n)
    (sym : Γ ⊢[PRAAx] symmetric G m) (piv : Γ ⊢[PRAAx] positivePivots G m)
    (sa : Γ ⊢[PRAAx] selfAdjoint G (matMul W B m k m) m) :
    let D := matMul W B m k m
    Γ ⊢[PRAAx] rationalLE (multiply (matTrace D m) (matTrace D m))
      (multiply (natCode (selectedRank G W m k)) (matTrace (matMul D D m m m) m)) := by
  intro D
  let P := selectedProjector G W m k
  have pr := selected_projector G W m k sym piv
  have fix := rationalEq_of_eq (matTrace_congr_matEq (fixes_product B pr.andE₂.andE₂))
  have tr := rationalEq_of_eq ((matTrace_congr_matEq pr.andE₁.andE₁).eqTrans pr.andE₂.andE₁)
  exact rationalLE_of_rationalEq (rationalEq_multiply_congr fix fix)
    (rationalEq_multiply_congr tr (rationalEq_refl _))
    (trace_self_adjoint_cauchy_schwarz G P D m sym piv pr.andE₁.andE₂ sa)

def momentTest (G W B m k u : PTm n) : Fm PTm n :=
  let D := matMul W B m k m
  let e := matTrace (matMul D D m m m) m
  selfAdjoint G D m ⋏ positive e ⋏
    rationalLE (multiply (natCode u) e) (multiply (matTrace D m) (matTrace D m))

theorem rank_of_moments (G W B m k u : PTm n)
    (sym : Γ ⊢[PRAAx] symmetric G m) (piv : Γ ⊢[PRAAx] positivePivots G m)
    (test : Γ ⊢[PRAAx] momentTest G W B m k u) :
    Γ ⊢[PRAAx] le u (selectedRank G W m k) := by
  have bound := transitive test.andE₂.andE₂ (selected_trace_square G W B m k sym piv test.andE₁)
  exact le_of_natCode_le (cancel_positive_rationalLE test.andE₂.andE₁
    (rationalLE_of_rationalEq (rationalEq_of_eq (multiply_commutative _ _))
      (rationalEq_of_eq (multiply_commutative _ _)) bound))

#print axioms rank_of_moments
#print axioms selected_projector
#print axioms selected_trace_square

end LeanProofs.IPRA.Analysis.RationalIndependentColumns
