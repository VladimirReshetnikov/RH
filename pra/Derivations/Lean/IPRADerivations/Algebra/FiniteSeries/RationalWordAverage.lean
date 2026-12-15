import IPRADerivations.Algebra.FiniteSeries.RationalWordLinear
import IPRADerivations.Analysis.Polynomials.Products.RationalWeightScaling

/-! # Move a common divisor of a word sum into its weights

The normalizing divisor is independent of the denominator in each
summand. The resulting table still works simultaneously for all words. -/

set_option autoImplicit false
set_option maxHeartbeats 1000000
set_option maxRecDepth 7400

namespace LeanProofs.IPRA.Algebra.FiniteSeries

open_ipra
open LeanProofs.IPRA.Foundations.KroneckerDegrees (word)
open LeanProofs.IPRA.Foundations.MasterCertificate (subst_entry)
open LeanProofs.IPRA.Analysis
open RationalConvolutionLinear (scaleWeights scale_weight_at subst_scaleWeights weightedTable)
open RationalNaturalFractions (inverseNat unitWeight subst_unitWeight)
open RationalArithmetic (subst_multiply)
open RationalAlgebra (multiply_congr multiply_associative multiply_commutative)
open RationalSumLinearity (scaledBody scaled_term sum_homogeneous)
open RationalFiniteSum (sum)

variable {n : ℕ} {Γ : List (Fm PTm n)} (f g : PTm 2)

theorem scale_word_terms (d L W A T B r e t c y z : PTm n)
    (terms : Γ ⊢[PRAAx] wordPowerTerms f g d L W A T B r e t c y) :
    Γ ⊢[PRAAx] wordPowerTerms f (scaledBody g) d L (scaleWeights z W T) A T B r e t c (pairT z y) := by
  unfold wordPowerTerms
  ipra_enter [hi] using [subst_inst2,subst_entry,subst_pairT,subst_scaleWeights,
    subst_multiply,subst_unitWeight,subst_wordPowerRead,subst_rationalWordTable]
  refine (scaled_term g _ _ _).eqTrans ?_
  refine (multiply_congr (.eqRefl _) (terms.allOpen.wk.impE hi)).eqTrans ?_
  exact (multiply_associative _ _ _).eqSymm.eqTrans
    (multiply_congr (scale_weight_at _ _ _ _ hi).eqSymm (.eqRefl _))

theorem averaged_word_sum (d L W A T B r e t c y M : PTm n)
    (w : Γ ⊢[PRAAx] word d L e t) (ht : Γ ⊢[PRAAx] le t d)
    (terms : Γ ⊢[PRAAx] wordPowerTerms f g d L W A T B r e t c y) :
    let P := weightedTable f (scaleWeights (inverseNat M) W T) A T (wordBlock d L)
    Γ ⊢[PRAAx] unitWeight (sum g T y) M ≐
      unitWeight (wordPowerRead d L (rationalWordTable d L P) B r e t) c := by
  intro P
  exact (multiply_commutative _ _).eqTrans ((sum_homogeneous g T (inverseNat M) y).eqSymm.eqTrans
    (weighted_word_sum f (scaledBody g) _ _ _ _ _ _ _ _ _ _ _ w ht
      (scale_word_terms f g _ _ _ _ _ _ _ _ _ _ _ _ terms)))

#print axioms scale_word_terms
#print axioms averaged_word_sum

end LeanProofs.IPRA.Algebra.FiniteSeries
