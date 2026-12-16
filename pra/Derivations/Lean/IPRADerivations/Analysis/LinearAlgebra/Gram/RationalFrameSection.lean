import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalFrameIntegral
import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalFrameFactor
import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalLiftVolume

import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalFrameCost

/-! # Integral bases on the two sides of the frame pairing -/

set_option autoImplicit false

namespace LeanProofs.IPRA.Analysis.RationalMetricGraph

open_ipra
open PairedDiscriminants (magnitude subst_magnitude)
open RationalCommonIndex (frameIndex)
open RationalDeterminantPrimeIntegral (integerMatrix)
open RationalFrameIndex (basis change)
open RationalIntegralBlocks (integerRect subst_integerRect)
open RationalIntegralProjection (rank sectionOf selected read reader_left)
open RationalMatrixAlgebra
open RationalPrimeValuation (nonzero)
open RationalScalarDeterminantGaussianEmbedding (determinant subst_determinant)

variable {n : ℕ} {Γ : List (Fm PTm n)} {R B a d u : PTm n}

theorem integral_section (nz : Γ ⊢[PRAAx] nonzero (sectionDet R a d)) :
    Γ ⊢[PRAAx] integerRect (sectionOf R a d) d a := by
  have ij := (selected (Γ := Γ) R a d).andE₂.andE₁
  ipra_rw [section_rank nz] at ij using [subst_integerRect]
  exact ij

theorem integral_basis (ib : Γ ⊢[PRAAx] integerRect B d u) (size : Γ ⊢[PRAAx] rank B d u ≐ a) :
    Γ ⊢[PRAAx] integerRect (basis B d u) d a ⋏ integerMatrix (change B d u) a ⋏
      frameIndex B d u ≐ magnitude (determinant (change B d u) a) := by
  have sat : Γ ⊢[PRAAx] integerRect (basis B d u) d (rank B d u) :=
    (RationalSaturation.saturated (reader_left (selected B d u) (read B d u))).andE₁
  have integral : Γ ⊢[PRAAx] integerRect (change B d u) (rank B d u) (rank B d u) :=
    (RationalFrameIndex.spec ib).andE₁
  ipra_rw [size] at sat using [subst_integerRect]
  ipra_rw [size] at integral using [subst_integerRect]
  refine .andI sat (.andI integral ?_)
  unfold frameIndex
  ipra_rw [size] using [subst_magnitude,subst_determinant]

#print axioms integral_section
#print axioms integral_basis

end LeanProofs.IPRA.Analysis.RationalMetricGraph
