import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalDualExact
import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalDualBudget

/-! # Field linearity and the exact scale for two trace tests -/

set_option autoImplicit false

namespace LeanProofs.IPRA.Analysis.PairedDiscriminants.TracePair

open_ipra
open GaussianRationalL1 (scalarAbs)
open GaussianRationalSyntheticBounds (natCode)
open RationalArgmin (rationalEq)
open RationalArithmetic (multiply)
open RationalBlockAlgebraDeterminant (isBlockAlgMat isBlockAlgMat_congr_matEq)
open RationalMatrixTraceAndProjectors (metricGram)
open RationalScalarDeterminantGaussianEmbedding (determinant)
open RationalSelectedTests (forms dual_forms dual_exact)

variable {n : ℕ} {Γ : List (Fm PTm n)} {H h N c d : PTm n}

def discriminant (s : TracePair n) (h : PTm n) := magnitude (determinant (s.trace h) h)

theorem exact_tests (s : TracePair n) (hh : Γ ⊢[PRAAx] le one h)
    (reg : Γ ⊢[PRAAx] s.regular H h)
    (sz : Γ ⊢[PRAAx] s.sizes h N c d) :
    let b := s.v*h
    let e := two*h
    let X := s.tests h
    let D := determinant (metricGram H X b e) e
    Γ ⊢[PRAAx] isBlockAlgMat s.E s.a two s.v h (forms H X b e) ⋏
      rationalEq (multiply (natCode (pw (d*s.discriminant h) two)) (scalarAbs D)) (natCode (pw c two)) := by
  unfold regular at reg
  ipra_rcases reg as ⟨field,star,nz,int,hg,hy,metric⟩
  have rows := dual_forms star nz hg hy metric
  exact .andI (isBlockAlgMat_congr_matEq (RationalMatrixAlgebra.matEq_symm rows.andE₂.andE₁) rows.andE₁)
    (dual_exact field star nz int hh hg hy metric sz.andE₂.andE₂)

#print axioms exact_tests

end LeanProofs.IPRA.Analysis.PairedDiscriminants.TracePair
