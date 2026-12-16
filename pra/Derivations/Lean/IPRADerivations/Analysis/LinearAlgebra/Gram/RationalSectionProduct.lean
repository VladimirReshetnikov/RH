import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalPairFactor
import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalIndexFactor
import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalFrameSection

import IPRADerivations.Analysis.LinearAlgebra.Local.RationalDualRetraction

/-! # A section determinant bounds both lattice indices

The chosen columns have integral coordinates in the image frame.
Their determinant contributes in addition to the index of the
frame in its saturation. The remaining factor is a nonzero
integral pairing against the section. -/

set_option autoImplicit false

namespace LeanProofs.IPRA.Analysis.RationalMetricGraph

open_ipra
open GaussianRationalRowIndependence (transpose)
open PairedDiscriminants (magnitude)
open RationalCommonIndex (frameIndex)
open RationalDeterminantPrimeIntegral (integerMatrix determinant_denominator_one)
open RationalDualRetraction (integer_transpose)
open RationalFrameIndex (basis change)
open RationalIntegralBlocks (integerRect integer_mul)
open RationalIntegralProjection (rank sectionOf)
open RationalMatrixAlgebra
open RationalPrimeValuation (nonzero)
open RationalScalarDeterminantGaussianEmbedding (determinant)
open RationalSupMetric (denominatorOf)

variable {n : ℕ} {Γ : List (Fm PTm n)} {R G Y B a d u : PTm n}

def columnIndex (B Y d u a : PTm n) :=
  magnitude (determinant (matMul (RationalIntegralProjection.map B d u) Y a u a) a)

theorem section_product (ib : Γ ⊢[PRAAx] integerRect B d u)
    (iy : Γ ⊢[PRAAx] integerRect Y u a) (ig : Γ ⊢[PRAAx] integerMatrix G d)
    (size : Γ ⊢[PRAAx] rank B d u ≐ a)
    (rows : Γ ⊢[PRAAx] matEq R (matMul (transpose (matMul B Y d u a) d a) G a d d) a d)
    (nz : Γ ⊢[PRAAx] nonzero (sectionDet R a d)) :
    Γ ⊢[PRAAx] le (frameIndex B d u * columnIndex B Y d u a * denominatorOf (sectionDet R a d))
      (magnitude (sectionDet R a d)) := by
  have fac := RationalFrameIndex.factor ib iy size
  have split := pair_factor (sectionOf R a d) fac.andE₂ rows
  ipra_rcases integral_basis ib size as ⟨ik,ia,idx⟩
  have iu := integer_mul (integer_mul (integer_transpose ik) ig) (integral_section nz)
  refine le_congr (congrMul (congrMul idx.eqSymm (.eqRefl _)) (.eqRefl _)) (.eqRefl _) ?_
  exact index_factor nz split (determinant_denominator_one _ a ia)
    (determinant_denominator_one _ a fac.andE₁) (determinant_denominator_one _ a iu)

#print axioms section_product

end LeanProofs.IPRA.Analysis.RationalMetricGraph
