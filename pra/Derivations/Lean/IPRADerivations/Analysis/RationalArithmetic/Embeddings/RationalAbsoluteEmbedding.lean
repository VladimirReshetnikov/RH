import IPRADerivations.Analysis.RationalArithmetic.Representations.RationalAbsoluteProduct

/-! # The Gaussian one-norm of an embedded rational is its absolute value -/

set_option autoImplicit false

namespace LeanProofs.IPRA.Analysis.RationalGaussianEmbedding

open_ipra
open LeanProofs.IPRA.Foundations.GapDecision (zabs zabs_congr)
open ComplexLogarithmRemainder (eval_re_code eval_im_code)
open GaussianL1 (norm1 abs_ofNat)
open GaussianRationalL1 (scalarAbs scalar_abs_represents qL1 qL1_represents)
open RationalArgmin (denominator_positive rationalEq)
open RationalRepresentations (represents_self)
open private same_fraction from
  IPRADerivations.Analysis.RationalArithmetic.Representations.RationalAbsoluteProduct

variable {n : ℕ} {Γ : List (Fm PTm n)}

theorem norm_native (a : ZT n) : Γ ⊢[PRAAx] norm1 (native a) ≐ zabs a := by
  unfold norm1 native
  exact (congrAdd (zabs_congr (eval_re_code _ _))
    ((zabs_congr (eval_im_code _ _)).eqTrans (abs_ofNat _))).eqTrans (add_zero _)

theorem abs_embed (x : PTm n) : Γ ⊢[PRAAx] rationalEq (qL1 (embed x)) (scalarAbs x) := by
  have h := qL1_represents (Γ := Γ) _ _ _ (denominator_positive x) (embed_represents x)
  refine same_fraction (denominator_positive x) ?_ (scalar_abs_represents x _ _ (represents_self x))
  exact GaussianRationalHorner.scalar_congr (.eqRefl _) (ZT.derive (by
    simp only [ZT.toZ_ofNat, Q.sound (norm_native (Γ := Γ) (RationalSupMetric.numeratorOf x))]))
    (.eqRefl _) h

#print axioms norm_native
#print axioms abs_embed

end LeanProofs.IPRA.Analysis.RationalGaussianEmbedding
