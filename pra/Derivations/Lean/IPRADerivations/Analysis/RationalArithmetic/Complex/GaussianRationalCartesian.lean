import IPRADerivations.Core.RewriteTactics
import IPRADerivations.Analysis.RationalArithmetic.Complex.GaussianRationalConjugation
import IPRADerivations.Analysis.Trigonometry.Arctangent.Cayley.Coordinates.GaussianArctangentCayleyValues

/-! Writing a Gaussian rational as the value of a rational linear
polynomial at the imaginary unit. The two coordinates are recovered
up to the canonical recoding, even for arbitrary input codes. -/

set_option autoImplicit false
set_option maxHeartbeats 530000

namespace LeanProofs.IPRA.Analysis.GaussianRationalCartesian

open_ipra
open ComplexLogarithmRemainder (eval_re_code eval_im_code)
open GaussianArctangentCayleyValues (imaginaryCode imaginaryPoint)
open GaussianRationalConjugation (point point_represents point_canonical)
open GaussianRationalHorner (qzero qadd qmul qadd_canonical qadd_represents qmul_represents
  zero_represents ofGaussian_canonical ofGaussian_represents canonical_unique represents_congr)
open GaussianRationalL1 (rawGaussian rawDen raw_represents raw_den_positive)
open GaussianRationalMetric (qnegative qnegative_represents qnegative_canonical)
open GaussianRationalReciprocal (re_conjugate im_conjugate)
open GaussianRationalSyntheticDivision (qone qzero_canonical qadd_congr qmul_congr)
open GaussianRootAlgebra (equal_of_values equal_refl re_add im_add re_mul im_mul re_zero im_zero
  re_one im_one re_neg im_neg)
open GaussianTranslatedNonconstant (recode recode_represents recode_canonical)
open RationalGaussianEmbedding (embed native embed_congr embed_from_representation recode_pair
  embed_zero scalarZero scalar_recode_zero)

variable {n : ℕ} {Γ : List (Fm PTm n)}

ipra_subst imaginaryCode [ComplexLogarithmRemainder.subst_code]
ipra_subst imaginaryPoint [GaussianRationalHorner.subst_ofGaussian,subst_imaginaryCode]

theorem square : Γ ⊢[PRAAx] qadd (qmul (imaginaryPoint : PTm n) imaginaryPoint) qone ≐ qzero := by
  have u := ofGaussian_represents (Γ := Γ) imaginaryCode one (le_refl one)
  have sq := represents_congr (.eqRefl _) (equal_refl _) (one_mul one)
    (qmul_represents _ _ _ _ one one (le_refl _) (le_refl _) u u)
  have a := qadd_represents _ qone _ _ one (le_refl _) sq (ofGaussian_represents _ _ (le_refl _))
  apply canonical_unique _ _ _ _ (qadd_canonical _ _) qzero_canonical (le_refl one) _ (zero_represents _)
  apply represents_congr (.eqRefl _) _ (.eqRefl _) a
  apply equal_of_values <;>
    simp only [imaginaryCode,re_add,im_add,re_mul,im_mul,eval_re_code,eval_im_code,re_zero,im_zero,
      re_one,im_one,ZT.toZ_ofNat] <;> ipra_simps <;> ring

theorem conjugate : Γ ⊢[PRAAx] point (imaginaryPoint : PTm n) ≐ qnegative imaginaryPoint := by
  have u := ofGaussian_represents (Γ := Γ) imaginaryCode one (le_refl one)
  apply canonical_unique _ _ _ _ (point_canonical _) (qnegative_canonical _) (le_refl one) _
    (qnegative_represents _ _ _ u)
  apply represents_congr (.eqRefl _) _ (.eqRefl _) (point_represents _ _ _ (le_refl _) u)
  apply equal_of_values <;>
    simp only [imaginaryCode,re_conjugate,im_conjugate,re_neg,im_neg,eval_re_code,eval_im_code,
      ZT.toZ_ofNat]
  ipra_simps
  ring

theorem coordinates (q : PTm n) :
    Γ ⊢[PRAAx] qadd (qmul (embed (sndT q)) imaginaryPoint) (embed (fstT q)) ≐ recode q := by
  let D := rawDen q
  have hd := raw_den_positive (Γ := Γ) q
  have h := raw_represents (Γ := Γ) q
  have b := qmul_represents _ _ _ _ D one hd (le_refl _)
    (embed_from_representation _ _ _ h.andE₂) (ofGaussian_represents imaginaryCode one (le_refl _))
  have a := qadd_represents _ _ _ _ D hd
    (represents_congr (.eqRefl _) (equal_refl _) (show Γ ⊢[PRAAx] D * one ≐ D by ipra_ring) b)
    (embed_from_representation _ _ _ h.andE₁)
  apply canonical_unique _ _ _ _ (qadd_canonical _ _) (recode_canonical _) hd _ (recode_represents q)
  apply represents_congr (.eqRefl _) _ (.eqRefl _) a
  apply equal_of_values <;>
    simp only [native,imaginaryCode,re_add,im_add,re_mul,im_mul,eval_re_code,eval_im_code,
      ZT.toZ_ofNat] <;> ipra_simps <;> ring

theorem pair (b a : PTm n) :
    Γ ⊢[PRAAx] qadd (qmul (embed b) imaginaryPoint) (embed a) ≐
      pairT (RationalArithmetic.recode a) (RationalArithmetic.recode b) := by
  have c := (coordinates (Γ := Γ) (pairT a b)).eqTrans (recode_pair _)
  ipra_rw [fst_pair a b,snd_pair a b] at c
  exact c

theorem pair_zero {a b : PTm n}
    (h : Γ ⊢[PRAAx] qadd (qmul (embed b) imaginaryPoint) (embed a) ≐ qzero) :
    Γ ⊢[PRAAx] embed b ≐ qzero ⋏ embed a ≐ qzero := by
  have eq := (pair b a).eqSymm.eqTrans (h.eqTrans embed_zero.eqSymm)
  have eb := (snd_pair _ _).eqSymm.eqTrans ((congrSnd eq).eqTrans (snd_pair _ _))
  have ea := (fst_pair _ _).eqSymm.eqTrans ((congrFst eq).eqTrans (fst_pair _ _))
  exact .andI ((congrPairT (eb.eqTrans scalar_recode_zero.eqSymm) (.eqRefl scalarZero)).eqTrans embed_zero)
    ((congrPairT ea (.eqRefl scalarZero)).eqTrans embed_zero)

#print axioms square
#print axioms conjugate
#print axioms coordinates
#print axioms pair_zero

end LeanProofs.IPRA.Analysis.GaussianRationalCartesian
