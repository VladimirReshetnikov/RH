import IPRADerivations.Analysis.Polynomials.Coefficients.NamedCoefficients.GaussianCoefficientNameBounds
import IPRADerivations.Analysis.RationalArithmetic.FiniteProducts.Estimates.RationalProductBounds
import IPRADerivations.Analysis.RationalArithmetic.FiniteProducts.FactorOperations.RationalProductBlocks
import IPRADerivations.Analysis.RationalArithmetic.FiniteProducts.FactorOperations.RationalProductCorrection
import IPRADerivations.Core.EvalTactics

/-! # Bounding a rational product by scaling each factor

For each index choose a positive radius A/B. If the factor has magnitude
at most (A/B)^e and the reciprocal scale has magnitude at most B/A, then
the scaled product has magnitude at most one. When every scale is nonzero
a single multiplication recovers the original product code. -/

set_option autoImplicit false
set_option maxHeartbeats 900000
set_option maxRecDepth 16000

namespace LeanProofs.IPRA.Analysis.RationalProductNormalization

open_ipra
open GaussianCoefficientNameBounds (bounded_radius_mono)
open GaussianRationalMetric (bounded subst_bounded)
open GaussianRationalReciprocal (bound_congr bounded_power bounded_product)
open RationalAlgebra (multiply_associative multiply_congr)
open RationalArgmin (rationalEq subst_rationalEq)
open RationalArithmetic (multiply subst_multiply)
open RationalDividedPowers (distributed scalar_one_power)
open RationalDivision (multiply_reciprocal_right rationalEq_of_eq reciprocal subst_reciprocal)
open RationalFiniteProduct (product subst_product)
open RationalGaussianEmbedding (embed embed_multiply subst_embed)
open RationalPrimeValuation (nonzero)
open RationalProductBlocks (product_mul_one)
open RationalProductBounds (nonzero_product product_bound)
open RationalProductCorrection (product_correction_code reciprocal_correction)
open RationalScalarPowerGaussianEmbedding (power powerF power_embedding subst_power)

variable {n : ℕ} {Γ : List (Fm PTm n)} {f c a b : PTm 2} {e N x : PTm n}

def factor (f c : PTm 2) : PTm 2 :=
  let x := sndT (var 1)
  multiply (inst2 f (var 0) x) (power (reciprocal (inst2 c (var 0) x)) (fstT (var 1)))

def scaledProduct (f c : PTm 2) (e N x : PTm n) := product (factor f c) N (pairT e x)
ipra_subst scaledProduct [subst_product,subst_pairT]

theorem factor_at (f c : PTm 2) (i e x : PTm n) :
    Γ ⊢[PRAAx] inst2 (factor f c) i (pairT e x) ≐
      multiply (inst2 f i x) (power (reciprocal (inst2 c i x)) e) := by
  ipra_eval! [factor,subst_multiply,subst_power,subst_reciprocal,subst_inst2]

def positiveRatios (a b : PTm 2) (N x : PTm n) :=
  Fm.all (lt (var 0) (Syn.shift N) ⟶
    le one (inst2 a (var 0) (Syn.shift x)) ⋏ le one (inst2 b (var 0) (Syn.shift x)))

def factorCaps (f a b : PTm 2) (e N x : PTm n) :=
  Fm.all (lt (var 0) (Syn.shift N) ⟶
    bounded (embed (inst2 f (var 0) (Syn.shift x)))
      (pw (inst2 a (var 0) (Syn.shift x)) (Syn.shift e))
      (pw (inst2 b (var 0) (Syn.shift x)) (Syn.shift e)))

def reciprocalCaps (c a b : PTm 2) (N x : PTm n) :=
  Fm.all (lt (var 0) (Syn.shift N) ⟶
    bounded (embed (reciprocal (inst2 c (var 0) (Syn.shift x))))
      (inst2 b (var 0) (Syn.shift x)) (inst2 a (var 0) (Syn.shift x)))

theorem scaled_factor_bound {F C A B : PTm n}
    (ha : Γ ⊢[PRAAx] le one A) (hb : Γ ⊢[PRAAx] le one B)
    (h : Γ ⊢[PRAAx] bounded (embed F) (pw A e) (pw B e))
    (hc : Γ ⊢[PRAAx] bounded (embed C) B A) :
    Γ ⊢[PRAAx] bounded (embed (multiply F (power C e))) one one := by
  have inv := bound_congr (power_embedding C e).eqSymm (.eqRefl _) (.eqRefl _)
    (bounded_power _ _ _ _ ha hc)
  have cap := bounded_product _ _ _ _ _ _ (pw_one_le hb e) (pw_one_le ha e) h inv
  refine bound_congr (embed_multiply _ _).eqSymm (.eqRefl _) (.eqRefl _) ?_
  exact bounded_radius_mono _ _ _ _ _ (Common.one_le_mul _ _ (pw_one_le hb e) (pw_one_le ha e))
    (le_refl one) (le_congr (by ipra_ring) (by ipra_ring) (le_refl (pw A e * pw B e))) cap

theorem scaled_product_bound (pos : Γ ⊢[PRAAx] positiveRatios a b N x)
    (caps : Γ ⊢[PRAAx] factorCaps f a b e N x) (inv : Γ ⊢[PRAAx] reciprocalCaps c a b N x) :
    Γ ⊢[PRAAx] bounded (embed (scaledProduct f c e N x)) one one := by
  refine bound_congr (.eqRefl _) (pw_base_one N) (.eqRefl _)
    (product_bound (factor f c) N (pairT e x) one ?_)
  ipra_enter [hi] using [subst_pairT]
  ipra_rw [factor_at] using [subst_bounded,subst_embed]
  have ab := pos.allOpen.wk.impE hi
  exact scaled_factor_bound ab.andE₁ ab.andE₂ (caps.allOpen.wk.impE hi) (inv.allOpen.wk.impE hi)

variable (live : Γ ⊢[PRAAx] Fm.all (lt (var 0) (Syn.shift N) ⟶
    nonzero (inst2 c (var 0) (Syn.shift x))))
include live

theorem scaled_product_recover_code :
    Γ ⊢[PRAAx] multiply (scaledProduct f c e N x) (power (product c N x) e) ≐ product f N x := by
  refine product_correction_code (factor f c) f c N e (pairT e x) x x ?_
  ipra_enter [hi] using [subst_pairT]
  ipra_rw [factor_at] using [subst_rationalEq,subst_multiply]
  exact reciprocal_correction _ _ (live.allOpen.wk.impE hi)

theorem scaled_product_recover :
    Γ ⊢[PRAAx] rationalEq (multiply (scaledProduct f c e N x) (power (product c N x) e))
      (product f N x) :=
  rationalEq_of_eq (scaled_product_recover_code live)

theorem scaled_product_code :
    Γ ⊢[PRAAx] scaledProduct f c e N x ≐
      multiply (product f N x) (power (reciprocal (product c N x)) e) := by
  have hc := nonzero_product c N x live
  have recover := scaled_product_recover_code (e := e) (f := f) live
  let C := product c N x
  have cancel := (distributed (Γ := Γ) C (reciprocal C) e).eqSymm.eqTrans
    ((congrAp2 powerF (.eqRefl e) (multiply_reciprocal_right C hc)).eqTrans (scalar_one_power e))
  exact (product_mul_one (factor f c) N (pairT e x)).eqSymm.eqTrans
    ((multiply_congr (.eqRefl (scaledProduct f c e N x)) cancel.eqSymm).eqTrans
      ((multiply_associative _ _ _).eqSymm.eqTrans (multiply_congr recover (.eqRefl _))))

#print axioms factor_at
#print axioms scaled_factor_bound
#print axioms scaled_product_bound
#print axioms scaled_product_recover_code
#print axioms scaled_product_recover
#print axioms scaled_product_code

end LeanProofs.IPRA.Analysis.RationalProductNormalization
