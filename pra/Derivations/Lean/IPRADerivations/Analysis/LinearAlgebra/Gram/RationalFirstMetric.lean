import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalDualBudget

/-! # The two diagonal Gram blocks of the trace-dual tests

The field pairing has scalar diagonal blocks. Passing to trace-dual
coordinates multiplies each on the right by the inverse trace form. -/

set_option autoImplicit false

namespace LeanProofs.IPRA.Analysis.PairedDiscriminants.TracePair

open_ipra
open GaussianRationalSyntheticBounds (natCode)
open RationalBlockSchur (blk blk_congr_matEq)
open RationalKernelProduct (scalar_rows)
open RationalLocalInversion (scaleMat)
open RationalMatrixAlgebra
open RationalMatrixTraceAndProjectors (metricGram)
open RationalPositiveDefiniteInverse (ratInv)
open RationalSelectedTests (blockDiagonal_at dual_metric)
open RationalStarAlgebraTraceForm (blk_mul_blockMetric_right)

variable {n : ℕ} {Γ : List (Fm PTm n)} {H h N c d i : PTm n}

theorem test_block (s : TracePair n) (reg : Γ ⊢[PRAAx] s.regular H h)
    (size : Γ ⊢[PRAAx] s.sizes h N c d) (hi : Γ ⊢[PRAAx] lt i two) :
    Γ ⊢[PRAAx] matEq (blk (metricGram H (s.tests h) (s.v*h) (two*h)) i i h)
      (scaleMat (natCode N) (ratInv (s.trace h) h) h h) h h := by
  unfold regular at reg
  ipra_rcases reg as ⟨_field,star,nz,_int,hg,hy,metric⟩
  let T := ratInv (s.trace h) h
  have gram := dual_metric star nz hg hy metric
  refine matEq_trans (blk_congr_matEq gram hi hi)
    (matEq_trans (blk_mul_blockMetric_right (s.pairing h) T two two h i i hi hi) ?_)
  exact matEq_trans (matMul_congr_left T h h h (blockDiagonal_at size.andE₁ hi)) (scalar_rows N T h h)

theorem first_metric (s : TracePair n) (reg : Γ ⊢[PRAAx] s.regular H h)
    (size : Γ ⊢[PRAAx] s.sizes h N c d) :
    Γ ⊢[PRAAx] matEq (blk (metricGram H (s.tests h) (s.v*h) (two*h)) zero zero h)
      (scaleMat (natCode N) (ratInv (s.trace h) h) h h) h h :=
  s.test_block reg size (Order.lt_succ_of_le (zero_le one))

theorem second_metric (s : TracePair n) (reg : Γ ⊢[PRAAx] s.regular H h)
    (size : Γ ⊢[PRAAx] s.sizes h N c d) :
    Γ ⊢[PRAAx] matEq (blk (metricGram H (s.tests h) (s.v*h) (two*h)) one one h)
      (scaleMat (natCode N) (ratInv (s.trace h) h) h h) h h :=
  s.test_block reg size (Order.lt_succ_of_le (le_refl one))

#print axioms test_block
#print axioms first_metric
#print axioms second_metric

end LeanProofs.IPRA.Analysis.PairedDiscriminants.TracePair
