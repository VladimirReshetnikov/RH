import IPRADerivations.Analysis.RationalArithmetic.Complex.GaussianRationalConjugation
import IPRADerivations.Analysis.RationalArithmetic.Embeddings.GaussianRealPoints
import IPRADerivations.Analysis.RationalArithmetic.FiniteProducts.GaussianConstantProduct
import IPRADerivations.Analysis.RationalArithmetic.Norms.GaussianBounds.GaussianRationalInvertibleNorm
import IPRADerivations.Analysis.RationalArithmetic.Powers.GaussianIntegerFractionPowers
import IPRADerivations.Analysis.RationalArithmetic.Powers.GaussianLevelScalar
import IPRADerivations.Core.Chain
import IPRADerivations.Foundations.PowerCommutationAndZeroSlack

/-! # Clearing a conjugate power from the Gaussian level scalar

For a Gaussian integer p of positive squared norm N, multiplication by
the d-th power of its conjugate sends the scalar to N^v. This determines
the scalar uniquely among canonical Gaussian rationals, including its
phase. All exponents are internal and may be zero. -/

set_option autoImplicit false

namespace LeanProofs.IPRA.Analysis.GaussianLevelScalar

open_ipra
open LeanProofs.IPRA.Foundations.PowerCommutationAndZeroSlack (pw_one_base)
open ComplexLogarithmRemainder (code eval_re_code eval_im_code scale normSq normSq_eval)
open GaussianConstantProduct (natural_power)
open GaussianIntegerFractionPowers (fraction_power)
open GaussianRationalConjugation (point point_canonical point_congr point_mul point_power point_represents)
open GaussianRealPoints (point_naturalPoint)
open GaussianRationalHorner (canonical canonical_unique ofGaussian ofGaussian_canonical
  ofGaussian_congr ofGaussian_represents qmul qmul_canonical qmul_represents
  represents_congr represents_rescale)
open GaussianRationalInvertibleNorm (qmul_cancel_of_inverse)
open GaussianRationalNaturalScale (naturalPoint natural_point_represents natural_point_one
  subst_naturalPoint)
open GaussianRationalPowerAlgebra (power_product qmul_commutative)
open GaussianRationalReciprocal (power powerF re_conjugate im_conjugate)
open GaussianRationalSyntheticDivision (qmul_congr qone)
open GaussianRootAlgebra (equal_of_values equal_refl re_mul im_mul re_scale im_scale re_one im_one)
open PowerRootReductionAndLowerFloors (normSq_power)

variable {n : ℕ} {Γ : List (Fm PTm n)} {p N d v z : PTm n}

theorem scaled_mul_conjugate (t : PTm n) (hp : Γ ⊢[PRAAx] normSq p ≐ N)
    (hn : Γ ⊢[PRAAx] le one N) :
    Γ ⊢[PRAAx] qmul (ofGaussian (scale t p) N) (point (ofGaussian p one)) ≐ naturalPoint t := by
  have prod := qmul_represents _ _ _ _ N one hn (le_refl _)
    (ofGaussian_represents (scale t p) _ hn)
    (point_represents _ _ _ (le_refl _) (ofGaussian_represents p one (le_refl _)))
  have target := represents_rescale _ _ _ N (natural_point_represents (Γ := Γ) t)
  refine canonical_unique _ _ _ _ (qmul_canonical _ _) (ofGaussian_canonical _ _ (le_refl _)) hn
    (represents_congr (.eqRefl _) ?_ (Common.mul_one_right _) prod)
    (represents_congr (.eqRefl _) (equal_refl _) (one_mul _) target)
  apply equal_of_values
  · rw [re_mul,re_scale,im_scale,re_conjugate,im_conjugate,re_scale,re_scale,re_one,
      ← natEq hp,normSq_eval]
    ring
  · rw [im_mul,re_scale,im_scale,re_conjugate,im_conjugate,im_scale,im_scale,im_one]
    ring

theorem paired_powers (v : PTm n) (hp : Γ ⊢[PRAAx] normSq p ≐ N) (hn : Γ ⊢[PRAAx] le one N) :
    Γ ⊢[PRAAx] qmul (power (ofGaussian p one) v) (power (point (ofGaussian p one)) v) ≐
      naturalPoint (pw N v) := by
  have scale_eq : Γ ⊢[PRAAx] ofGaussian p one ≐ ofGaussian (scale N p) N :=
    canonical_unique _ _ _ _ (ofGaussian_canonical _ _ (le_refl _)) (ofGaussian_canonical _ _ hn)
      hn (represents_congr (.eqRefl _) (equal_refl _) (one_mul _)
        (represents_rescale _ _ _ N (ofGaussian_represents p one (le_refl _))))
      (ofGaussian_represents _ _ hn)
  have pair := (qmul_congr scale_eq (.eqRefl _)).eqTrans (scaled_mul_conjugate N hp hn)
  exact ipra_chain [← power_product _ _ _,congrAp2 powerF (.eqRefl _) pair,natural_power _ _]

theorem scalar_clear (d v : PTm n) (hp : Γ ⊢[PRAAx] normSq p ≐ N)
    (hn : Γ ⊢[PRAAx] le one N) :
    Γ ⊢[PRAAx] qmul (scalar p N d v) (power (point (ofGaussian p one)) d) ≐
      naturalPoint (pw N v) := by
  have h := (normSq_power p d (Γ := Γ)).eqTrans (congrAp2 powF (.eqRefl d) hp)
  have e := (fraction_power p one d (Γ := Γ) (le_refl one)).eqTrans
    (ofGaussian_congr (.eqRefl _) (pw_one_base _))
  exact (qmul_congr (.eqRefl _) ((point_power _ _).eqSymm.eqTrans (point_congr e))).eqTrans
    (scaled_mul_conjugate _ h (pw_one_le hn d))

theorem scalar_unique (hp : Γ ⊢[PRAAx] normSq p ≐ N) (hn : Γ ⊢[PRAAx] le one N)
    (hz : Γ ⊢[PRAAx] canonical z)
    (h : Γ ⊢[PRAAx] qmul z (power (point (ofGaussian p one)) d) ≐ naturalPoint (pw N v)) :
    Γ ⊢[PRAAx] z ≐ scalar p N d v := by
  have inv : Γ ⊢[PRAAx] qmul (power (point (ofGaussian p one)) d) (scalar p N d zero) ≐ qone := by
    refine (qmul_commutative _ _).eqTrans ((scalar_clear d zero hp hn).eqTrans ?_)
    ipra_rw [pw_zero] using [subst_naturalPoint]
    exact natural_point_one
  exact qmul_cancel_of_inverse _ _ _ _ inv hz (ofGaussian_canonical _ _ (pw_one_le hn d))
    (ipra_chain [qmul_commutative _ _,h,← scalar_clear _ _ hp hn,qmul_commutative _ _])

/-- The sign of the imaginary coordinate is reversed exactly. -/
theorem point_integer (a b : ZT n) :
    Γ ⊢[PRAAx] point (ofGaussian (code a b) one) ≐ ofGaussian (code a (-b)) one := by
  refine canonical_unique _ _ _ _ (point_canonical _) (ofGaussian_canonical _ _ (le_refl _))
    (le_refl one) (represents_congr (.eqRefl _) ?_ (.eqRefl _)
      (point_represents _ _ _ (le_refl _) (ofGaussian_represents _ _ (le_refl _))))
    (ofGaussian_represents _ _ (le_refl _))
  apply equal_of_values <;> simp only [re_conjugate,im_conjugate,eval_re_code,eval_im_code,ZT.toZ_neg]

theorem scalar_conjugate (d v : PTm n) {q : PTm n} (hp : Γ ⊢[PRAAx] normSq p ≐ N)
    (hq : Γ ⊢[PRAAx] normSq q ≐ N) (hn : Γ ⊢[PRAAx] le one N)
    (e : Γ ⊢[PRAAx] point (ofGaussian p one) ≐ ofGaussian q one) :
    Γ ⊢[PRAAx] point (scalar p N d v) ≐ scalar q N d v := by
  refine scalar_unique hq hn (point_canonical _) ?_
  have pow := (point_power _ d).eqTrans (congrAp2 powerF (.eqRefl _) (point_congr e))
  exact ipra_chain [qmul_congr (.eqRefl _) pow.eqSymm,← point_mul _ _,
    point_congr (scalar_clear d v hp hn),point_naturalPoint _]

#print axioms scaled_mul_conjugate
#print axioms paired_powers
#print axioms scalar_clear
#print axioms scalar_unique
#print axioms point_integer
#print axioms scalar_conjugate

end LeanProofs.IPRA.Analysis.GaussianLevelScalar
