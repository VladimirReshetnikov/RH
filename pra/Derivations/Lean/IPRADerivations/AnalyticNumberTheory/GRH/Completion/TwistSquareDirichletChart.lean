import IPRADerivations.Analysis.Gamma.Zeta.Dirichlet.Tails.GaussianGammaZetaDirichletRowDecay
import IPRADerivations.Core.CongruenceTactic
import IPRADerivations.Core.IntCertificates

/-! On the common denominator `2k`, doubling the square-pair exponent
gives the native shifted Dirichlet chart of the reciprocal-series prefix. -/

set_option autoImplicit false

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TwistSquareDirichletChart

open_ipra
open LeanProofs.IPRA.Analysis
open ComplexLogarithmRemainder (add scale oneCode re normSq)
open GaussianRootAlgebra (equal equal_of_values re_add im_add re_scale im_scale re_one im_one)
open GaussianEulerPositiveScalingConstant
  (exponentData radius inverseF inverseData exponentF)
open GaussianGammaCanonicalExponent (constantF)
open GaussianGammaEulerHeadShift (shifted)
open GaussianGammaEulerHeadLower (translated)
open GaussianNameArithmetic (multiplyData subst_multiplyData)
open GaussianPositiveRationalLogarithm (logF)
open GaussianRationalHorner (ofGaussian ofGaussian_represents ofGaussian_canonical represents_congr canonical_unique)

variable {n : ℕ} {Γ : List (Fm PTm n)}
local notation "𝔞" t:max => Groth.ι (IPRA.Q.mk Γ t)

def pairNumerator (k : PTm n) : PTm n := scale (k+two) oneCode
def prefixNumerator : PTm n := scale (num 4) oneCode

ipra_subst pairNumerator
ipra_subst prefixNumerator

/-- The exponent is (1+2/k) after shifting, with inverse gap
parameter (k), as required by the finite Dirichlet row bound. -/
theorem prefix_source (k : PTm n) (hk : Γ ⊢[PRAAx] le two k) :
    Γ ⊢[PRAAx] GaussianEulerIntegralGammaIdentification.source prefixNumerator one (two*k) k := by
  have hK := le_trans Common.one_le_two hk
  have hB := Common.one_le_two_mul k hK
  have small : Γ ⊢[PRAAx] le (num 4) (two*k) :=
    le_congr (by ipra_ring) (.eqRefl _) (mul_le_mul_left two hk)
  have read : Γ ⊢[PRAAx] normSq (prefixNumerator : PTm n) ≐ num 4*num 4 :=
    (ComplexLogarithmRemainder.normSq_scale (num 4) oneCode).eqTrans
      ((congrMul (.eqRefl _) ComplexLogarithmRemainder.normSq_one).eqTrans (by ipra_ring))
  have disk : Γ ⊢[PRAAx] ComplexLogarithmRemainder.bounded prefixNumerator (one*(two*k)) :=
    le_congr read.eqSymm (by ipra_ring) (sq_le_sq small)
  have gap : Γ ⊢[PRAAx] GaussianEulerLowerPowerCoefficients.realLower prefixNumerator k (two*k) := by
    unfold GaussianEulerLowerPowerCoefficients.realLower
    refine zle_of_comb (𝔞 (two*k)) ?_ (nn_term _)
    simp only [prefixNumerator, ZT.toZ_mul, ZT.toZ_ofNat, re_scale, re_one]
    ipra_simps
    ring
  exact .andI (.andI hK (.andI (.andI hB disk) gap)) (le_refl one)

private theorem doubled_numerator (k : PTm n) :
    Γ ⊢[PRAAx] equal (add (pairNumerator k) (pairNumerator k)) (shifted prefixNumerator (two*k)) := by
  apply equal_of_values <;>
    simp only [pairNumerator, prefixNumerator, shifted, translated, re_add, im_add,
      re_scale, im_scale, re_one, im_one] <;>
    ipra_simps <;> ring

/-- The doubled reciprocal exponent has the exact data of the shifted
Dirichlet row, including its numerical radius. -/
theorem doubled_data_at (k j : PTm n) (hk : Γ ⊢[PRAAx] le one k) :
    Γ ⊢[PRAAx] inverseData (add (pairNumerator k) (pairNumerator k)) (two*k) j one ≐
      inverseData (shifted prefixNumerator (two*k)) (two*k) j one := by
  let B := two*k
  let z := add (pairNumerator k) (pairNumerator k)
  let w := shifted prefixNumerator B
  let L := GaussianPositiveRationalLogarithm.data j one
  have hB := Common.one_le_two_mul k hk
  have coeff : Γ ⊢[PRAAx] ofGaussian z B ≐ ofGaussian w B :=
    canonical_unique _ _ w B (ofGaussian_canonical z B hB) (ofGaussian_canonical w B hB) hB
      (represents_congr (.eqRefl _) (doubled_numerator k) (.eqRefl _) (ofGaussian_represents z B hB))
      (ofGaussian_represents w B hB)
  have exponentEq : Γ ⊢[PRAAx] exponentData z B j one ≐ exponentData w B j one := by
    unfold exponentData
    ipra_congr (multiplyData constantF logF (var 0) (var 1) : PTm 2)
      with [coeff, .eqRefl L] using [subst_multiplyData]
  have radiusEq : Γ ⊢[PRAAx] radius z B j one ≐ radius w B j one := by
    unfold radius
    ipra_congr (GaussianNameBounds.U exponentF (var 0) : PTm 1)
      with [exponentEq] using [GaussianNameBounds.subst_U]
  exact congrPairT radiusEq (congrPairT (.eqRefl _) exponentEq)

/-- Each doubled reciprocal sample is the sample used by the shifted
Dirichlet evaluator at the same row precision. -/
theorem doubled_sample_at (p k j : PTm n) (hk : Γ ⊢[PRAAx] le one k) :
    Γ ⊢[PRAAx] ap2 inverseF p (inverseData (add (pairNumerator k) (pairNumerator k)) (two*k) j one) ≐
      ap2 inverseF p (inverseData (shifted prefixNumerator (two*k)) (two*k) j one) :=
  congrAp2 inverseF (.eqRefl p) (doubled_data_at k j hk)

#print axioms prefix_source
#print axioms doubled_data_at
#print axioms doubled_sample_at

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TwistSquareDirichletChart
