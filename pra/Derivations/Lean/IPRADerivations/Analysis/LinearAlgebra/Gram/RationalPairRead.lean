import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalDualBudget
import IPRADerivations.Analysis.LinearAlgebra.Local.RationalKernelCoordinates

/-! # Reading a field pairing from the rational Gram matrix

The trace metric acts on every block by the same left factor.
Regularity makes that factor cancellable. -/

set_option autoImplicit false

namespace LeanProofs.IPRA.Analysis.PairedDiscriminants.TracePair

open_ipra
open RationalBlockSchur (blk blk_congr_matEq)
open RationalKernelProduct (cancel_left)
open RationalMatrixAlgebra
open RationalMatrixTraceAndProjectors (metricGram)
open RationalSelectedTests (trace_tests)
open RationalStarAlgebraTraceForm (blockMetric blk_mul_blockMetric_left)

variable {n : ℕ} {Γ : List (Fm PTm n)}
variable {H h i j A : PTm n}

theorem pair_gram (s : TracePair n) (reg : Γ ⊢[PRAAx] s.regular H h) :
    Γ ⊢[PRAAx] matEq (metricGram H s.Y (s.v*h) (two*h))
      (matMul (blockMetric (s.trace h) two h) (s.pairing h) (two*h) (two*h) (two*h))
      (two*h) (two*h) := by
  unfold regular at reg
  ipra_rcases reg as ⟨_field,star,nz,_int,hg,hy,metric⟩
  have rows := (trace_tests star nz hg hy metric).andE₂.andE₁
  exact matEq_trans (matMul_congr_left s.Y (two*h) (s.v*h) (two*h) rows)
    (matMul_assoc _ _ s.Y (two*h) (two*h) (s.v*h) (two*h))

theorem pair_gram_block (s : TracePair n) (reg : Γ ⊢[PRAAx] s.regular H h)
    (hi : Γ ⊢[PRAAx] lt i two) (hj : Γ ⊢[PRAAx] lt j two) :
    Γ ⊢[PRAAx] matEq (blk (metricGram H s.Y (s.v*h) (two*h)) i j h)
      (matMul (s.trace h) (blk (s.pairing h) i j h) h h h) h h :=
  matEq_trans (blk_congr_matEq (s.pair_gram reg) hi hj)
    (blk_mul_blockMetric_left (s.trace h) (s.pairing h) two two h i j hi hj)

theorem pair_read (s : TracePair n) (reg : Γ ⊢[PRAAx] s.regular H h)
    (hi : Γ ⊢[PRAAx] lt i two) (hj : Γ ⊢[PRAAx] lt j two)
    (eq : Γ ⊢[PRAAx] matEq (blk (metricGram H s.Y (s.v*h) (two*h)) i j h)
      (matMul (s.trace h) A h h h) h h) :
    Γ ⊢[PRAAx] matEq (blk (s.pairing h) i j h) A h h :=
  cancel_left reg.andE₂.andE₂.andE₁ (matEq_trans (matEq_symm (s.pair_gram_block reg hi hj)) eq)

#print axioms pair_gram_block
#print axioms pair_read

end LeanProofs.IPRA.Analysis.PairedDiscriminants.TracePair
