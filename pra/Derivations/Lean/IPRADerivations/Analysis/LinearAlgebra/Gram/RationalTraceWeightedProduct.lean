import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalTraceWeightedSeed

/-! # Compare the minors computed by two inverse charts -/

set_option autoImplicit false
set_option maxHeartbeats 850000
set_option maxRecDepth 14000

namespace LeanProofs.IPRA.Analysis.RationalMetricGraph.Coordinates

open_ipra
open PairedDiscriminants (magnitude)
open PairedDiscriminants.TracePair (frameMinor)
open RationalAbsoluteProduct (abs_congr)
open RationalDeterminantPrimeIntegral (integerMatrix)
open RationalDivision (rationalEq_trans rationalEq_symm)
open RationalIntegralBlocks (integerRect integer_rect_of_matEq)
open RationalMatrixAlgebra
open RationalOrthogonalBasis (natCode_inj)
open RationalPrimeValuation (nonzero)
open RationalScalarDeterminantGaussianEmbedding (determinant)

variable {n : ℕ} {Γ : List (Fm PTm n)} {T h t d p N : PTm n}

theorem weighted_product (x : Coordinates n) (F : PTm n)
    (dim : Γ ⊢[PRAAx] d ≐ p+h+(t*h+t*h))
    (it : Γ ⊢[PRAAx] integerMatrix T h) (hn : Γ ⊢[PRAAx] le one N) :
    let r := t*h
    let y := x.weighted T t h d
    let X := x.pulled F p h d r
    let Y := y.pulled F p h d r
    (Γ ⊢[PRAAx] nonzero (determinant (y.chart p h d r) d)) →
    (Γ ⊢[PRAAx] integerRect (matMul x.constraint X r d (r+h)) r (r+h)) →
    (Γ ⊢[PRAAx] integerRect (matMul x.negPart X h d (r+h)) h (r+h)) →
    (Γ ⊢[PRAAx] integerRect (matMul y.constraint Y r d (r+h)) r (r+h) ⋏
      integerRect (matMul y.negPart Y h d (r+h)) h (r+h) ⋏
      frameMinor (y.products Y N h r d) N t h ≐
        frameMinor (x.products X N h r d) N t h * pw (magnitude (determinant T h)) t) := by
  intro r y X Y nz top bot
  let q := r+h
  have eq := x.weighted_pulled F dim nz
  have wt := x.weighted_top it top
  have ht := integer_rect_of_matEq (wellFormedRect_matMul _ _ _ _ _)
    (matMul_congr_right y.constraint r d q eq) wt
  have hb := integer_rect_of_matEq (wellFormedRect_matMul _ _ _ _ _)
    (matMul_congr_right y.negPart h d q eq) bot
  refine .andI ht (.andI hb (Prf.eqTrans ?_ (x.weighted_minor hn it top bot)))
  refine natCode_inj (rationalEq_trans (rationalEq_symm (y.frame_measure hn ht hb)) ?_)
  have rows := matMul_congr_right (RationalBlockMatrices.vcatMat y.constraint y.negPart r h d) q d q eq
  exact rationalEq_trans (abs_congr (determinant_congr_matEq _ _ q rows)) (y.frame_measure hn wt bot)

#print axioms weighted_product

end LeanProofs.IPRA.Analysis.RationalMetricGraph.Coordinates
