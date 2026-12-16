import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalLiftedMinor

/-! # A diagonal side from a factorization on the original lift

A nonsingular test Gram matrix forces the full family of tests.
The integral row map factors before either basis change. Its determinant
bound therefore applies to the actual selected minor. -/

set_option autoImplicit false
set_option maxHeartbeats 1250000
set_option maxRecDepth 11500

namespace LeanProofs.IPRA.Analysis.PairedDiscriminants.CutData

open_ipra
open RationalBlockMatrices (vcatMat hcatMat)
open RationalBlockTriangular (matAdd)
open RationalGramFactors (disc)
open RationalIntegralBlocks (integerRect integer_mul)
open GaussianRationalSyntheticBounds (natCode)
open GaussianRationalL1 (scalarAbs)
open RationalArgmin (rationalLE)
open RationalPrimeValuation (nonzero)
open RationalArithmetic (multiply)
open RationalDeterminantPrimeIntegral (integerMatrix)
open RationalScalarDeterminantGaussianEmbedding (determinant)
open RationalLevelColumns (lifts)
open RationalMatrixAlgebra
open RationalMatrixTraceAndProjectors (metricGram)
open RationalProjectedLevel (constraints)
open RationalSelectedTests (forms)
open RationalSupMetric (denominatorOf)
open RationalSymmetricFactorization (symmetric positivePivots)

variable {n : ℕ} {Γ : List (Fm PTm n)}
variable {P H A B C D X Z L F a b m k τ M f : PTm n}
variable {U V E e T N W G Y' O J' L' j t : PTm n}

theorem diagonal_side (z : CutData n) (N : PTm n) {I Y K K' L'' : PTm n}
    (hd : Γ ⊢[PRAAx] le one z.minor) (hi : Γ ⊢[PRAAx] le one z.index)
    (scale : Γ ⊢[PRAAx] T ≐ z.index*z.weight)
    (proj : Γ ⊢[PRAAx] Cut.projection A B C D H J' (forms H E b e) G Y' W K' L' a b e m k j t)
    (read : Γ ⊢[PRAAx] matEq W (matAdd (matMul O (hcatMat C D b m k) j b (m+k))
      (matMul L'' (constraints A B C D (forms H E b e) a b e m k) j (a+e) (m+k)) j (m+k)) j (m+k))
    (sp : Γ ⊢[PRAAx] symmetric P b) (pp : Γ ⊢[PRAAx] positivePivots P b)
    (inv : Γ ⊢[PRAAx] matEq (matMul L F b b b) (identityMat b) b b)
    (ix : Γ ⊢[PRAAx] integerRect X m b) (iz : Γ ⊢[PRAAx] integerRect Z k b)
    (hm : Γ ⊢[PRAAx] le one M)
    (src : Γ ⊢[PRAAx] lifts A B C D F X Z a b m k b)
    (ii : Γ ⊢[PRAAx] integerMatrix I e) (iy : Γ ⊢[PRAAx] integerRect Y e (m+k))
    (eq : Γ ⊢[PRAAx] matEq (matMul (forms H E b e) (hcatMat C D b m k) e b (m+k))
      (matAdd (matMul I Y e e (m+k)) (matMul K (hcatMat A B a m k) e a (m+k)) e (m+k)) e (m+k))
    (hr : Γ ⊢[PRAAx] le (RationalIntegralProjection.rank (vcatMat A C a b m) (a+b) m) (two*z.rank*f))
    (same : Γ ⊢[PRAAx] matEq U V b b)
    (nz : Γ ⊢[PRAAx] nonzero (determinant (metricGram H E b e) e))
    (det : Γ ⊢[PRAAx] rationalLE
      (multiply (natCode (pw z.minor two)) (scalarAbs (determinant (metricGram H E b e) e)))
      (natCode (pw z.term two)))
    (base : Γ ⊢[PRAAx] le (pw (τ*z.index) two*magnitude (disc H F b b))
      (pw z.minor two*denominatorOf (disc H F b b))) :
    let R := matMul I Y e e (m+k)
    let s := z.computeSide H U V A C X Z L F R E W G Y' a b m k M e j
    Γ ⊢[PRAAx] s.valid P H U V J' O b j t e τ T M N f ⋏
      le (magnitude (determinant I e)) (s.minorValue H b e) := by
  intro R s
  have ir := integer_mul ii iy
  have res := z.with_tests U V (forms H E b e) e sp pp inv ix iz hm src ir eq hr base
  have tests := s.cut.full_test N sp pp res.andE₁ res.andE₂.andE₁ same (.andI nz det)
  have h := z.side (U := U) (V := V) hd hi scale proj read sp pp inv ix iz hm src ir eq hr base tests.andE₂
  exact .andI h.andE₁ (z.factored H U V A C L F E W G Y' a j hm ix iz ii iy
    (matEq_refl R e (m+k)) res.andE₂.andE₁ tests.andE₁)

#print axioms diagonal_side

end LeanProofs.IPRA.Analysis.PairedDiscriminants.CutData
