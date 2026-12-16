import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalBorderResidual
import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalFrameScale
import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalIntegralFrame
import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalStackReorder
import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalStackVolume

/-! # The absolute determinant of the unscaled frame

Changing the sign of the lower rows preserves the Gram matrix. Scaling
them by N then multiplies the absolute determinant by exactly N^h. -/

set_option autoImplicit false

namespace LeanProofs.IPRA.Analysis.RationalMetricGraph

open_ipra
open GaussianRationalL1 (scalarAbs)
open GaussianRationalSyntheticBounds (natCode natCode_congr)
open PairedDiscriminants (magnitude subst_magnitude)
open PairedDiscriminants.TracePair (frameMinor)
open RationalAbsoluteProduct (abs_congr)
open RationalArgmin (rationalEq)
open RationalBlockMatrices (vcatMat)
open RationalBlockTriangular (matNeg matAdd_congr_matEq matMul_vcat_left)
open RationalCoupled (scaled_magnitude)
open RationalDeterminantPrimeIntegral (integerMatrix determinant_denominator_one)
open RationalDivision (rationalEq_trans rationalEq_of_eq)
open RationalImageTransport (integer_scale)
open RationalIntegralBlocks (integerRect integer_neg integer_vcat)
open RationalLocalExceptional (matMul_neg_left)
open RationalMatrixAlgebra
open RationalMatrixTraceAndProjectors (metricGram transpose_matNeg)
open RationalScalarDeterminantGaussianEmbedding (determinant)
open private neg_product from IPRADerivations.Analysis.LinearAlgebra.Gram.RationalBorderResidual
open private abs_integer from IPRADerivations.Analysis.LinearAlgebra.Gram.RationalUnimodularGram

variable {n : ℕ} {Γ : List (Fm PTm n)}

theorem gram_neg (G B h q : PTm n) :
    Γ ⊢[PRAAx] matEq (metricGram G (matNeg B h q) h q) (metricGram G B h q) q q := by
  have adj := matEq_trans (matMul_congr_left G q h h (transpose_matNeg (Γ := Γ) B h q))
    (matMul_neg_left _ G q h h)
  exact matEq_trans (matMul_congr_left _ q h q adj) (neg_product _ B q h q)

theorem stack_sign (A B p h : PTm n) :
    let q := p+h
    Γ ⊢[PRAAx] rationalEq (scalarAbs (determinant (vcatMat A B p h q) q))
      (scalarAbs (determinant (vcatMat A (matNeg B h q) p h q) q)) := by
  intro q
  apply volume_of_gram
  exact matEq_trans (stack_gram A B p h q) (matEq_trans
    (matAdd_congr_matEq (matEq_refl _ q q) (matEq_symm (gram_neg (identityMat h) B h q)))
    (matEq_symm (stack_gram A _ p h q)))

namespace Coordinates

variable {Y t d h N : PTm n}

theorem frame_measure (x : Coordinates n) (hn : Γ ⊢[PRAAx] le one N)
    (top : Γ ⊢[PRAAx] integerRect (matMul x.constraint Y (t*h) d (t*h+h)) (t*h) (t*h+h))
    (bot : Γ ⊢[PRAAx] integerRect (matMul x.negPart Y h d (t*h+h)) h (t*h+h)) :
    Γ ⊢[PRAAx] rationalEq (scalarAbs (determinant
      (matMul (vcatMat x.constraint x.negPart (t*h) h d) Y (t*h+h) d (t*h+h)) (t*h+h)))
      (natCode (frameMinor (x.products Y N h (t*h) d) N t h)) := by
  let r := t*h
  let q := r+h
  let M := x.products Y N h r d
  let B := x.unscaled Y h r d
  have im : Γ ⊢[PRAAx] integerMatrix M q := integer_vcat top (integer_neg (integer_scale N bot))
  have ib : Γ ⊢[PRAAx] integerMatrix B q := integer_vcat top (integer_neg bot)
  have factor := scaled_magnitude (.eqRefl q) im ib (x.products_scale Y N h r d)
  have base := abs_integer _ (determinant_denominator_one B q ib)
  refine rationalEq_trans (abs_congr (determinant_congr_matEq _ _ q
    (matMul_vcat_left x.constraint x.negPart Y r h d q))) ?_
  refine rationalEq_trans (stack_sign _ _ r h) (rationalEq_trans base (rationalEq_of_eq (natCode_congr ?_)))
  apply Prf.eqSymm
  unfold frameMinor
  have dim : Γ ⊢[PRAAx] (t+one)*h ≐ t*h+h := by ipra_ring
  refine Division.quo_eq_mul (Common.pos_of_one_le (pw_one_le hn h)) (Prf.eqTrans ?_ factor)
  ipra_congr (magnitude (var 0) : PTm 1) with [determinant_congr (.eqRefl M) dim]
    using [subst_magnitude]

#print axioms frame_measure

end Coordinates

end LeanProofs.IPRA.Analysis.RationalMetricGraph
