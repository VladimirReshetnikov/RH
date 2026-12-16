import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalLiftedSide
import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalFullCut
import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalTestSurjection
import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalSelectedFactors

/-! # An index in the original test rows survives both basis changes

If the tests have nonsingular Gram matrix, equality of the maps
forces full width. A left factor of the integral representative
on the original lift then contributes its entire determinant. -/

set_option autoImplicit false
set_option maxHeartbeats 870000
set_option maxRecDepth 11000

namespace LeanProofs.IPRA.Analysis.PairedDiscriminants

open_ipra
open GaussianRationalL1 (scalarAbs)
open GaussianRationalSyntheticBounds (natCode)
open RationalArgmin (rationalLE)
open RationalPrimeValuation (nonzero)
open RationalArithmetic (multiply)
open RationalBlockMatrices (vcatMat)
open RationalDeterminantPrimeIntegral (integerMatrix)
open RationalExceptionalImage (certificate product_lower)
open RationalImageLattice (basis solve)
open RationalIntegralBlocks (integerRect integer_vcat)
open RationalIntegralSplitting.Adapted (extra_contains)
open RationalMatrixAlgebra
open RationalMatrixTraceAndProjectors (matSub metricGram)
open RationalScalarDeterminantGaussianEmbedding (determinant)
open RationalSelectedTests (forms values right_inverse_of_nonzero testBound)
open RationalSymmetricFactorization (symmetric positivePivots)

variable {n : ℕ} {Γ : List (Fm PTm n)}
variable {P H U V E b e m τ M f R : PTm n}

def Cut.fullTest (x : Cut n) (H E b e : PTm n) :=
  nonzero (determinant (metricGram H E b e) e) ⋏ rationalLE
    (multiply (natCode (pw x.minor two)) (scalarAbs (determinant (metricGram H E b e) e)))
    (natCode (pw x.term two))

theorem Cut.full_test (x : Cut n) (N : PTm n)
    (sp : Γ ⊢[PRAAx] symmetric P b) (pp : Γ ⊢[PRAAx] positivePivots P b)
    (data : Γ ⊢[PRAAx] x.prepared P H U V (forms H E b e) b e m τ M f)
    (h : Γ ⊢[PRAAx] certificate (values H E x.extra b e x.q) R e x.q)
    (same : Γ ⊢[PRAAx] matEq U V b b)
    (full : Γ ⊢[PRAAx] x.fullTest H E b e) :
    Γ ⊢[PRAAx] e ≐ x.q ⋏ testBound (metricGram H E b e) e x.q N f x.term x.minor := by
  have size := x.full_width sp pp data h same (right_inverse_of_nonzero full.andE₁)
  exact .andI size (.orI₂ (.andI size full.andE₂))

variable {A C X Z L F W G Y a k j B D : PTm n}

theorem CutData.factored (z : CutData n) (H U V A C L F E W G Y a j : PTm n)
    (hm : Γ ⊢[PRAAx] le one M)
    (ix : Γ ⊢[PRAAx] integerRect X m b) (iz : Γ ⊢[PRAAx] integerRect Z k b)
    (ib : Γ ⊢[PRAAx] integerMatrix B e) (id : Γ ⊢[PRAAx] integerRect D e (m+k))
    (eq : Γ ⊢[PRAAx] matEq R (matMul B D e e (m+k)) e (m+k)) :
    let s := z.computeSide H U V A C X Z L F R E W G Y a b m k M e j
    (Γ ⊢[PRAAx] certificate (values H E s.cut.extra b e s.cut.q) s.entries e s.cut.q) →
    (Γ ⊢[PRAAx] e ≐ s.cut.q) →
    (Γ ⊢[PRAAx] le (magnitude (determinant B e)) (s.minorValue H b e)) := by
  intro s h size
  let J := vcatMat A C a b m
  let S := basis J X (a+b) m b M
  have is := (solve ix hm (le_refl (RationalIntegralProjection.rank J (a+b) m))).andE₁
  have it := (extra_contains (Γ := Γ) (matSub U V b b) (forms H E b e)
    b e (matMul F S b b b) b b).andE₁
  exact product_lower h size ib id eq (integer_vcat ix iz) is it

#print axioms Cut.full_test
#print axioms CutData.factored

end LeanProofs.IPRA.Analysis.PairedDiscriminants
