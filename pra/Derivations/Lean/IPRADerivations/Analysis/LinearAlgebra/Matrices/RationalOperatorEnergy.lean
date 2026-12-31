import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalMetricTraceInequalities
import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalSpectralAndTraceBounds

/-! # Operator bounds on rectangular families

An upper bound for the pullback of the output metric controls
the whole Gram matrix after applying the operator to any family
of columns. Taking a weighted trace gives the same factor for the
squared Hilbert–Schmidt norm, independently of the number of columns. -/

set_option autoImplicit false
set_option maxHeartbeats 850000
set_option maxRecDepth 18000

namespace LeanProofs.IPRA.Analysis.RationalMetricTraceInequalities

open_ipra
open RationalAlgebra (multiply_congr multiply_monotone_right)
open RationalArgmin (rationalLE rationalLE_congr)
open RationalArithmetic (multiply)
open RationalDivision (rationalEq_symm)
open RationalGramPullback (metricGram_right_factor)
open RationalLiftChainExchange (metricGram_scale_metric)
open RationalLocalInversion (scaleMat scaleMat_mul_left)
open RationalLoewnerAndFischer (loewnerLe_congr_matEq loewnerLe_metricGram)
open RationalMatrixAlgebra (matMul matEq_symm)
open RationalMatrixTraceAndProjectors (metricGram metricGram_symmetric matTrace_congr_matEq
  matTrace_scale)
open RationalOrderLaws (rationalLE_of_rationalEq)
open RationalPositiveDefiniteEquivalence (loewnerLe positivePivots_ratInv posSemiDef posSemiDef_at
  quadForm_scaleMat
  posSemiDef_of_positivePivots symmetric_scaleMat)
open RationalPositiveDefiniteInverse (ratInv_symmetric)
open RationalRepresentationOrder (nonneg_num_of_rationalLE_zero)
open RationalSpectralAndTraceBounds (loewnerLe_trace_mul_le)
open RationalSymmetricFactorization (symmetric positivePivots symmetric_positive_nonzero)

variable {n : ℕ} {Γ : List (Fm PTm n)} {A G H R m k s q : PTm n}

theorem loewnerLe_scale_mono {r : PTm n}
    (psd : Γ ⊢[PRAAx] posSemiDef H k) (le : Γ ⊢[PRAAx] rationalLE q r) :
    Γ ⊢[PRAAx] loewnerLe (scaleMat q H k k) (scaleMat r H k k) k := by
  unfold loewnerLe
  ipra_enter with [psd,le]
  exact rationalLE_of_rationalEq (rationalEq_symm (quadForm_scaleMat _ _ _ _))
    (rationalEq_symm (quadForm_scaleMat _ _ _ _))
    (multiply_monotone_right _ _ _ (nonneg_num_of_rationalLE_zero (posSemiDef_at psd)) le)

theorem metricGram_mul_le (V s : PTm n)
    (bound : Γ ⊢[PRAAx] loewnerLe (metricGram G A m k) (scaleMat q H k k) k) :
    Γ ⊢[PRAAx] loewnerLe (metricGram G (matMul A V m k s) m s)
      (scaleMat q (metricGram H V k s) s s) s :=
  loewnerLe_congr_matEq (matEq_symm (metricGram_right_factor G A V m k s))
    (metricGram_scale_metric q H V k s) (loewnerLe_metricGram _ _ V k s bound)

theorem hsNormSq_mul_le (V : PTm n)
    (sg : Γ ⊢[PRAAx] symmetric G m) (sh : Γ ⊢[PRAAx] symmetric H k)
    (sr : Γ ⊢[PRAAx] symmetric R s) (pr : Γ ⊢[PRAAx] positivePivots R s)
    (bound : Γ ⊢[PRAAx] loewnerLe (metricGram G A m k) (scaleMat q H k k) k) :
    Γ ⊢[PRAAx] rationalLE (hsNormSq G R (matMul A V m k s) m s)
      (multiply q (hsNormSq H R V k s)) := by
  have si := ratInv_symmetric R s sr (symmetric_positive_nonzero R s sr pr)
  have psd := posSemiDef_of_positivePivots _ s si (positivePivots_ratInv R s sr pr)
  have le := loewnerLe_trace_mul_le si psd (metricGram_symmetric _ _ _ _ sg)
    (symmetric_scaleMat q _ _ (metricGram_symmetric _ _ _ _ sh)) (metricGram_mul_le V s bound)
  exact rationalLE_congr (hsNormSq_eq_metricGram _ _ _ _ _).eqSymm
    (ipra_chain [matTrace_congr_matEq (scaleMat_mul_left _ _ _ _ _ _),
      matTrace_scale _ _ _, multiply_congr (.eqRefl q) (hsNormSq_eq_metricGram _ _ _ _ _).eqSymm])
    le

#print axioms loewnerLe_scale_mono
#print axioms metricGram_mul_le
#print axioms hsNormSq_mul_le

end LeanProofs.IPRA.Analysis.RationalMetricTraceInequalities
