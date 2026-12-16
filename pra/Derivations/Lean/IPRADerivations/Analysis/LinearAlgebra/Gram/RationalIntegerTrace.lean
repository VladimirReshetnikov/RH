import IPRADerivations.Analysis.LinearAlgebra.Local.RationalIntegralProduct
import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalStarAlgebraTraceForm
import IPRADerivations.Foundations.BoundedInductTactic

/-! # Integrality of traces and entries of the basis trace form

Every prefix of the diagonal sum has common denominator one.
Normalization therefore produces a code with denominator one. -/

set_option autoImplicit false

namespace LeanProofs.IPRA.Analysis.RationalIntegralBlocks

open_ipra
open LeanProofs.IPRA.Foundations.MasterCertificate (entry)
open GaussianPolynomialDeterminantTerms (cell)
open RationalDeterminantPrimeIntegral (integerMatrix subst_integerMatrix)
open RationalFiniteSum (denominator subst_denominator denominator_zero denominator_succ term)
open RationalIntegerNormalization (normalize_unit_denominator subst_normalize)
open RationalMatrixAlgebra (denominatorOf_congr)
open RationalMatrixTraceAndProjectors (diagSumBody inst2_diagSumBody matTrace)
open RationalStarAlgebraTraceForm (basisTraceGram basisTraceGram_at regRep colOfMat)
open RationalSupMetric (denominatorOf subst_denominatorOf)

variable {n : ℕ} {Γ : List (Fm PTm n)} {A E C h i j : PTm n}

private theorem trace_denominator (ha : Γ ⊢[PRAAx] integerMatrix A h)
    (hi : Γ ⊢[PRAAx] le i h) :
    Γ ⊢[PRAAx] denominator diagSumBody i A ≐ one := by
  ipra_binduct_upto i using [subst_denominator]
  · exact denominator_zero _ _
  · ipra_step [ih,hj] with [ha,hi] using [subst_integerMatrix,subst_denominator]
    ipra_scope j sh Δ
    have inside := lt_of_lt_of_le hj hi
    have step := denominator_succ (Γ := Δ) diagSumBody j (sh A)
    rw [term, inst2_diagSumBody] at step
    exact step.eqTrans ((congrMul ih (integer_at ha inside inside)).eqTrans (one_mul one))

theorem integer_trace (ha : Γ ⊢[PRAAx] integerMatrix A h) :
    Γ ⊢[PRAAx] denominatorOf (matTrace A h) ≐ one := by
  unfold matTrace RationalFiniteSum.sum
  ipra_rw [trace_denominator ha (le_refl h)] using [subst_denominatorOf,subst_normalize]
  exact normalize_unit_denominator _

theorem integer_basis_cell (he : Γ ⊢[PRAAx] integerMatrix (entry E j) h)
    (hi : Γ ⊢[PRAAx] lt i h) (hj : Γ ⊢[PRAAx] lt j h)
    (reg : Γ ⊢[PRAAx] integerMatrix (regRep E h (colOfMat C i h)) h) :
    Γ ⊢[PRAAx] denominatorOf (cell (basisTraceGram E C h) i j) ≐ one :=
  (denominatorOf_congr (basisTraceGram_at E C h i j hi hj)).eqTrans (integer_trace (integer_mul reg he))

#print axioms integer_trace
#print axioms integer_basis_cell

end LeanProofs.IPRA.Analysis.RationalIntegralBlocks
