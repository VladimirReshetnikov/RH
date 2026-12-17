import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalSectionProduct
import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalScaledIndex

/-! # Positive indices for the frame and its chosen generators -/

set_option autoImplicit false

namespace LeanProofs.IPRA.Analysis.RationalMetricGraph

open_ipra
open GaussianRationalRowIndependence (transpose)
open PairedDiscriminants (magnitude)
open RationalCommonIndex (frameIndex)
open RationalDeterminantPrimeIntegral (integerMatrix)
open RationalDivision (rationalEq_symm)
open RationalIntegralBlocks (integerRect)
open RationalIntegralProjection (rank sectionOf)
open RationalLocalSmith (nonzero_multiply_iff)
open RationalMatrixAlgebra
open RationalPrimeValuation (nonzero)
open RationalPrimeValuationOrder (nonzero_of_rationalEq)
open RationalSupMetric (denominatorOf)

variable {n : ℕ} {Γ : List (Fm PTm n)} {R G Y B a d u : PTm n}

theorem section_exact (ib : Γ ⊢[PRAAx] integerRect B d u)
    (iy : Γ ⊢[PRAAx] integerRect Y u a) (ig : Γ ⊢[PRAAx] integerMatrix G d)
    (upper : Γ ⊢[PRAAx] le (rank B d u) a)
    (rows : Γ ⊢[PRAAx] matEq R (matMul (transpose (matMul B Y d u a) d a) G a d d) a d)
    (nz : Γ ⊢[PRAAx] nonzero (sectionDet R a d)) :
    let i := frameIndex B d u
    let j := columnIndex B Y d u a
    let D := sectionDet R a d
    let P := sectionPair R G B a d u
    Γ ⊢[PRAAx] le one i ⋏ le one j ⋏ le one P ⋏ i*j*P*denominatorOf D ≐ magnitude D := by
  intro i j D P
  have size := frame_rank rows nz upper
  have fac := RationalFrameIndex.factor ib iy size
  have split := pair_factor (sectionOf R a d) fac.andE₂ rows
  have prod := (nonzero_multiply_iff _ _).iffMp (nonzero_of_rationalEq nz (rationalEq_symm split))
  have factors := (nonzero_multiply_iff _ _).iffMp prod.andE₁
  have idx := (integral_basis ib size).andE₂.andE₂
  exact .andI (le_congr (.eqRefl one) idx.eqSymm factors.andE₁)
    (.andI factors.andE₂ (section_product_exact ib iy ig size rows nz))

theorem section_factor (ib : Γ ⊢[PRAAx] integerRect B d u)
    (iy : Γ ⊢[PRAAx] integerRect Y u a) (ig : Γ ⊢[PRAAx] integerMatrix G d)
    (upper : Γ ⊢[PRAAx] le (rank B d u) a)
    (rows : Γ ⊢[PRAAx] matEq R (matMul (transpose (matMul B Y d u a) d a) G a d d) a d)
    (nz : Γ ⊢[PRAAx] nonzero (sectionDet R a d)) :
    let i := frameIndex B d u
    let j := columnIndex B Y d u a
    let D := sectionDet R a d
    Γ ⊢[PRAAx] le one i ⋏ le one j ⋏ le (i*j*denominatorOf D) (magnitude D) := by
  have eq := section_exact ib iy ig upper rows nz
  exact .andI eq.andE₁ (.andI eq.andE₂.andE₁ (drop_factor eq.andE₂.andE₂))

#print axioms section_exact
#print axioms section_factor

end LeanProofs.IPRA.Analysis.RationalMetricGraph
