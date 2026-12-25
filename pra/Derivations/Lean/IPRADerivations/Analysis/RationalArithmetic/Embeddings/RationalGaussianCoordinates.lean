import IPRADerivations.Core.InductTactics
import IPRADerivations.Core.LogicTactics
import IPRADerivations.Analysis.RationalArithmetic.Embeddings.RationalGaussianRealPart

/-! # Computing both coordinates of a finite Gaussian sum -/

set_option autoImplicit false
set_option maxHeartbeats 1000000
set_option maxRecDepth 10000

namespace LeanProofs.IPRA.Analysis.RationalGaussianRealPart

open_ipra
open GaussianRationalHorner (qmul qmul_canonical qmul_represents)
open GaussianRationalL1 (rawDen rawGaussian raw_represents raw_den_positive)
open GaussianRootAlgebra (im_mul)
open RationalGaussianEmbedding (embed embed_represents embed_zero native)
open RationalSupMetric (numeratorOf denominatorOf)

variable {n : ℕ} {Γ : List (Fm PTm n)}

theorem imag_product (a b : PTm n) :
    Γ ⊢[PRAAx] sndT (qmul a (embed b)) ≐ RationalArithmetic.multiply (sndT a) b := by
  have hv := qmul_represents (Γ := Γ) a (embed b) (rawGaussian a)
    (native (numeratorOf b)) (rawDen a) (denominatorOf b) (raw_den_positive a)
    (RationalArgmin.denominator_positive b) (raw_represents a) (embed_represents b)
  apply RationalFiniteSum.canonical_equal _ _ _ _ _ _ (qmul_canonical _ _).andE₂.andE₂
    (RationalArithmetic.multiply_guard _ _) hv.andE₂ (RationalArithmetic.multiply_value _ _)
    (GaussianRationalHorner.positive_product _ _ (raw_den_positive a) (RationalArgmin.denominator_positive b))
    (RationalArithmetic.product_denominator_positive _ _)
  ipra_lc [im_mul,native,rawGaussian,rawDen,RationalArithmetic.productDenominator,
    ComplexLogarithmRemainder.eval_re_code,ComplexLogarithmRemainder.eval_im_code]

def imagBody (t : PTm 2) := sndT t

theorem imag_sum (t : PTm 2) (N x : PTm n) :
    Γ ⊢[PRAAx] sndT (GaussianRationalFiniteSum.sum t N x) ≐
      RationalFiniteSum.sum (imagBody t) N x := by
  ipra_induct N using [subst_sndT,GaussianRationalFiniteSum.subst_sum,RationalFiniteSum.subst_sum]
  · exact ((congrSnd (GaussianRationalFiniteSum.sum_zero t x)).eqTrans
      ((congrSnd embed_zero).eqSymm.eqTrans (snd_pair _ _))).eqTrans
        (rational_sum_zero (imagBody t) x).eqSymm
  · ipra_step [ih] using [subst_sndT,GaussianRationalFiniteSum.subst_sum,RationalFiniteSum.subst_sum]
    ipra_scope i sh Δ shifting [x]
    have termEq : Δ ⊢[PRAAx] sndT (inst2 t i x') ≐ RationalFiniteSum.term (imagBody t) i x' := by
      simp only [RationalFiniteSum.term,imagBody,inst2,subst_sndT]
      exact .eqRefl _
    exact ((congrSnd (GaussianRationalFiniteSum.sum_succ t i x')).eqTrans (snd_pair _ _)).eqTrans
      ((RationalAlgebra.add_congr ih termEq).eqTrans (RationalFiniteSum.sum_succ _ _ _).eqSymm)

theorem pair_sum (t : PTm 2) (N x : PTm n) :
    Γ ⊢[PRAAx] GaussianRationalFiniteSum.sum t N x ≐
      pairT (RationalFiniteSum.sum (realBody t) N x) (RationalFiniteSum.sum (imagBody t) N x) :=
  (GaussianRationalFiniteSum.sum_canonical t N x).andE₁.eqTrans
    (congrPairT (real_sum t N x) (imag_sum t N x))

#print axioms imag_product
#print axioms imag_sum
#print axioms pair_sum

end LeanProofs.IPRA.Analysis.RationalGaussianRealPart
