import IPRADerivations.Analysis.Polynomials.CompanionMatrices.RationalMonicConstantRows
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalIndexFrame

/-! Congruence modulo the defining polynomial is a quantifier-free
test on the stored remainders. Read a product through its two reduced
operands, even when the two products have different degree bounds. -/

set_option autoImplicit false
set_option maxHeartbeats 300000
set_option maxRecDepth 6500

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalIndexResidues

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.SequenceComposition (length subst_length)
open GaussianPolynomialMonicCompanion (monic_length monic_head)
open GaussianRationalMonicProductRemainder (productDecomposition reducedProductRemainder reduced_product_coefficients)
open GaussianRationalMonicReduction (reducedRemainder reducedQuotient reduction_evaluation
  remainder_canonical remainder_length quotient_length remainder_succ subst_reducedRemainder)
open GaussianRationalPolynomialBuffers (addBody)
open GaussianRationalPolynomialProduct (product subst_product)
open RationalMonicExactEmbeddingCap (polynomial subst_polynomial)
open TerminalIndexSplit (agrees multiplies)
open RationalMonicConstantRows (constructed)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def reduce (F m A a : PTm n) := reducedRemainder (polynomial F m) A m a

ipra_subst reduce [subst_polynomial,subst_reducedRemainder]

theorem code (F m A a B b : PTm n)
    (h : Γ ⊢[PRAAx] agrees (reduce F m A a) (reduce F m B b) m) :
    Γ ⊢[PRAAx] reduce F m A a ≐ reduce F m B b :=
  constructed GaussianRationalPolynomialBuffers.addBody GaussianRationalPolynomialBuffers.addBody
    _ _ m m _ _ (remainder_succ (polynomial F m) A m a) (remainder_succ (polynomial F m) B m b) (.eqRefl _) h

theorem multiplication (F m A a B b C c : PTm n)
    (hm : Γ ⊢[PRAAx] le one m)
    (ha : Γ ⊢[PRAAx] length A ≐ succ a) (hb : Γ ⊢[PRAAx] length B ≐ succ b)
    (hc : Γ ⊢[PRAAx] length C ≐ succ c)
    (h : Γ ⊢[PRAAx] multiplies A B C) :
    Γ ⊢[PRAAx] reduce F m (product (reduce F m A a) (reduce F m B b) (pred m) (pred m))
      (pred m+pred m) ≐ reduce F m C c := by
  apply code
  refine reduced_product_coefficients (polynomial F m) A B (reducedQuotient (polynomial F m) C m c)
    (reduce F m C c) m a b (succ c) hm (monic_length _ _ _) (monic_head _ _ _) ha hb
    (quotient_length _ _ _ _) (remainder_length _ _ _ _) (remainder_canonical _ _ _ _) ?_
  unfold productDecomposition
  ipra_enter with [hm,hc] using [subst_length,subst_reduce]
  exact h.allOpen.eqTrans (reduction_evaluation _ _ _ _ _ hm (monic_length _ _ _) (monic_head _ _ _) hc)

theorem times {F m A a B b C c U u V v W w : PTm n}
    (hm : Γ ⊢[PRAAx] le one m)
    (ha : Γ ⊢[PRAAx] length A ≐ succ a) (hb : Γ ⊢[PRAAx] length B ≐ succ b)
    (hc : Γ ⊢[PRAAx] length C ≐ succ c) (hu : Γ ⊢[PRAAx] length U ≐ succ u)
    (hv : Γ ⊢[PRAAx] length V ≐ succ v) (hw : Γ ⊢[PRAAx] length W ≐ succ w)
    (h : Γ ⊢[PRAAx] multiplies A B C) (g : Γ ⊢[PRAAx] multiplies U V W)
    (x : Γ ⊢[PRAAx] reduce F m A a ≐ reduce F m U u)
    (y : Γ ⊢[PRAAx] reduce F m B b ≐ reduce F m V v) :
    Γ ⊢[PRAAx] reduce F m C c ≐ reduce F m W w := by
  refine (multiplication _ _ _ _ _ _ _ _ hm ha hb hc h).eqSymm.eqTrans ?_
  ipra_rw [x,y] using [subst_reduce,subst_product]
  exact multiplication _ _ _ _ _ _ _ _ hm hu hv hw g

#print axioms code
#print axioms multiplication
#print axioms times

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalIndexResidues
