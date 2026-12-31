import IPRADerivations.Analysis.RationalArithmetic.FiniteProducts.GaussianMonomial
import IPRADerivations.Analysis.RationalArithmetic.FiniteProducts.Estimates.RationalMonomialBound
import IPRADerivations.Analysis.RationalArithmetic.Norms.GaussianBounds.GaussianFiniteSumSquaredNorm

/-! # Rational values of Gaussian monomials

The squared modulus of a Gaussian monomial is the rational monomial
on the squared moduli, with exactly the same exponents. For real bases
one can instead transport the monomial through the rational embedding. -/

set_option autoImplicit false
set_option maxHeartbeats 780000

namespace LeanProofs.IPRA.Analysis.GaussianMonomial

open_ipra
open GaussianFiniteSumSquaredNorm (normBody)
open GaussianRationalFiniteProduct (product_zero product_succ)
open GaussianRationalMetric (qnormSq subst_qnormSq)
open GaussianRationalPowerAlgebra (norm_one)
open GaussianRationalProductWitness (norm_multiply qnormSq_congr)
open GaussianRationalReciprocal (power powerF subst_power power_zero power_succ)
open GaussianRationalSyntheticDivision (qmul_congr)
open RationalAlgebra (multiply_congr)
open RationalFiniteProduct (product subst_product)
open RationalGaussianEmbedding (embed subst_embed embed_one embed_multiply embed_congr)
open RationalScalarPowerGaussianEmbedding (power_embedding)

variable {n : ℕ} {Γ : List (Fm PTm n)}

theorem norm_power (z k : PTm n) :
    Γ ⊢[PRAAx] qnormSq (power z k) ≐ RationalScalarPowerGaussianEmbedding.power (qnormSq z) k := by
  ipra_induct k using [subst_power,subst_qnormSq,RationalScalarPowerGaussianEmbedding.subst_power]
  · exact ipra_chain [qnormSq_congr (power_zero _),norm_one,
      ← RationalScalarPowerGaussianEmbedding.power_zero _]
  · ipra_step [ih] using [subst_power,subst_qnormSq,RationalScalarPowerGaussianEmbedding.subst_power]
    exact ipra_chain [qnormSq_congr (power_succ _ _),norm_multiply _ _,
      multiply_congr ih (.eqRefl _),← RationalScalarPowerGaussianEmbedding.power_succ _ _]

theorem norm_monomial_of (f e r : PTm 2) (N x y z : PTm n)
    (h : Γ ⊢[PRAAx] Fm.all (lt (var 0) (Syn.shift N) ⟶
      qnormSq (inst2 f (var 0) (Syn.shift x)) ≐ inst2 r (var 0) (Syn.shift z))) :
    Γ ⊢[PRAAx] qnormSq (monomial f e N x y) ≐
      product (RationalMonomialBound.powers r e) N (pairT z y) := by
  ipra_induct_upto N using [subst_qnormSq,subst_monomial,subst_product]
  · exact ipra_chain [qnormSq_congr (product_zero _ _),norm_one,← RationalFiniteProduct.product_zero _ _]
  · ipra_step [ih,_hi] using [subst_qnormSq,subst_monomial,subst_product]
    refine ipra_chain [qnormSq_congr (product_succ _ _ _),norm_multiply _ _,
      multiply_congr ih ?_,← RationalFiniteProduct.product_succ _ _ _]
    exact ipra_chain [qnormSq_congr (powers_at _ _ _ _ _),norm_power _ _,
      congrAp2 RationalScalarPowerGaussianEmbedding.powerF (.eqRefl _) h.atBoundedStep,
      ← RationalMonomialBound.powers_at _ _ _ _ _]

theorem norm_monomial (f e : PTm 2) (N x y : PTm n) :
    Γ ⊢[PRAAx] qnormSq (monomial f e N x y) ≐
      product (RationalMonomialBound.powers (normBody f) e) N (pairT x y) := by
  refine norm_monomial_of _ _ _ _ _ _ _ ?_
  ipra_enter [_hi]
  simp only [normBody,inst2,subst_qnormSq]
  exact .eqRefl _

theorem monomial_of_embed (f e r : PTm 2) (N x y z : PTm n)
    (h : Γ ⊢[PRAAx] Fm.all (lt (var 0) (Syn.shift N) ⟶
      inst2 f (var 0) (Syn.shift x) ≐ embed (inst2 r (var 0) (Syn.shift z)))) :
    Γ ⊢[PRAAx] monomial f e N x y ≐
      embed (product (RationalMonomialBound.powers r e) N (pairT z y)) := by
  ipra_induct_upto N using [subst_embed,subst_monomial,subst_product]
  · exact ipra_chain [product_zero _ _,← embed_one,← embed_congr (RationalFiniteProduct.product_zero _ _)]
  · ipra_step [ih,_hi] using [subst_embed,subst_monomial,subst_product]
    refine ipra_chain [product_succ _ _ _,qmul_congr ih ?_,← embed_multiply _ _,
      ← embed_congr (RationalFiniteProduct.product_succ _ _ _)]
    exact ipra_chain [powers_at _ _ _ _ _,congrAp2 powerF (.eqRefl _) h.atBoundedStep,
      ← power_embedding _ _,← embed_congr (RationalMonomialBound.powers_at _ _ _ _ _)]

#print axioms norm_power
#print axioms norm_monomial_of
#print axioms norm_monomial
#print axioms monomial_of_embed

end LeanProofs.IPRA.Analysis.GaussianMonomial
