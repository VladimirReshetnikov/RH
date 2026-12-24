import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalSignedPairs
import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalSliceProducts
import IPRADerivations.Analysis.LinearAlgebra.Local.RationalRealDefectBound
import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalNegacyclicIntegral

/-! # Bounding one pair of rows by the Gaussian multiplication error -/

set_option autoImplicit false
set_option maxRecDepth 12000
set_option maxHeartbeats 2000000

namespace LeanProofs.IPRA.Analysis.RationalRowEvaluation

open_ipra
open LeanProofs.IPRA.Foundations.MasterCertificate (entry)
open GaussianL1 (norm1)
open GaussianRationalMetric (bounded)
open GaussianRationalReciprocal (bound_congr)
open RationalArithmetic (multiply)
open RationalBlockMatrices (subMat)
open RationalDivision (subtract subtract_rationalEq_congr rationalEq_multiply_congr
  rationalEq_subtract_congr rationalEq_refl rationalEq_of_eq rationalEq_trans)
open RationalGaussianEmbedding (embed embed_congr)
open RationalIntegralBlocks (integerBasis integerRect)
open RationalMatrixAlgebra (matMul matEq pairTerm)
open RationalNegacyclic (integer_standard)
open RationalSignedInteger (natCode)
open RationalSignedTranspose (dual evenRow dual_pair selector_pair)
open RationalStarAlgebraTraceForm (stdCol)

variable {n : ℕ} {Γ : List (Fm PTm n)} {G E d N b i j Q Δ U V : PTm n}

/-- A real and imaginary row together contribute just the real part
of the multiplication error, even when the rows are given by slices. -/
theorem pair_defect (dim : Γ ⊢[PRAAx] d ≐ two*N) (hb : Γ ⊢[PRAAx] lt b N)
    (hi : Γ ⊢[PRAAx] lt i d) (hj : Γ ⊢[PRAAx] lt j d)
    (su : Γ ⊢[PRAAx] matEq (subMat G (b*two+zero) zero one d) U one d)
    (sv : Γ ⊢[PRAAx] matEq (subMat G (b*two+one) zero one d) V one d)
    (base : Γ ⊢[PRAAx] integerBasis E d)
    (iu : Γ ⊢[PRAAx] integerRect U one d) (iv : Γ ⊢[PRAAx] integerRect V one d)
    (err : Γ ⊢[PRAAx] le (norm1 (defect E d Q U V (stdCol d i) (stdCol d j))) Δ) :
    Γ ⊢[PRAAx] bounded (embed (subtract
      (multiply (natCode Q) (pairTerm (evenRow d) (matMul G (entry E i) d d d) zero j b))
      (pairTerm (dual G d) G i j b))) Δ one := by
  have len := (dim.eqTrans (mul_comm _ _)).eqSymm
  have he := lt_congr (.eqRefl _) len (Order.mul_add_lt_mul hb Common.one_le_two)
  have ho := lt_congr (.eqRefl _) len (Order.mul_add_lt_mul hb (le_refl two))
  have src := rationalEq_trans (selector_pair _ _ he ho) (slice_product E he hi hj su)
  have dst := rationalEq_trans (rationalEq_of_eq (dual_pair G j hi he ho))
    (rationalEq_subtract_congr
      (rationalEq_multiply_congr (slice_standard he hi su) (slice_standard he hj su))
      (rationalEq_multiply_congr (slice_standard ho hi sv) (slice_standard ho hj sv)))
  have eq := subtract_rationalEq_congr (rationalEq_multiply_congr (rationalEq_refl (natCode Q)) src) dst
  exact bound_congr (embed_congr eq.eqSymm) (.eqRefl _) (.eqRefl _)
    (real_defect_bound base iu iv (integer_standard hi) (integer_standard hj) err)

#print axioms pair_defect

end LeanProofs.IPRA.Analysis.RationalRowEvaluation
