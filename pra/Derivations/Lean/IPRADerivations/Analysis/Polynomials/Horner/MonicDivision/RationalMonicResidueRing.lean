import IPRADerivations.Analysis.Polynomials.CompanionMatrices.RationalMonicConstantRows
import IPRADerivations.Analysis.Polynomials.RootFinding.Reconstruction.MonicReduction.GaussianRationalMonicProductRemainder
import IPRADerivations.Core.BinderTactics
import IPRADerivations.Core.RewriteTactics

/-! # Arithmetic of computed monic remainders

Products are compared at independent degree bounds. Congruence
for sums, products and scalar multiples gives a quantifier-free
invariant for computations on stored coefficient lists. -/

set_option autoImplicit false
set_option maxHeartbeats 430000
set_option maxRecDepth 8000

namespace LeanProofs.IPRA.Analysis.RationalMonicResidues

open_ipra
open LeanProofs.IPRA.Foundations.SequenceComposition (length subst_length)
open GaussianPolynomialMonicCompanion (monic_length monic_head)
open GaussianRationalCoefficientScaling (scaled evaluation_linearity scaled_length qmul_add)
open GaussianRationalHorner (evaluate qadd qmul canonical)
open GaussianRationalMonicProductRemainder (productDecomposition reduced_product_coefficients)
open GaussianRationalMonicReduction (reducedRemainder reducedQuotient reduction_evaluation
  remainder_canonical remainder_length quotient_length remainder_succ subst_reducedRemainder
  added_canonical singleton singleton_length singleton_evaluation)
open GaussianRationalMonicRemainderUniqueness (sameDecomposition remainder_coefficients_unique_lengths)
open GaussianRationalPolynomialBuffers (added added_length added_evaluation subst_added)
open GaussianRationalPolynomialProduct (product subst_product product_length product_evaluation)
open GaussianRationalSumAlgebra (qadd_associative qadd_swap_tail)
open GaussianRationalSyntheticDivision (qadd_congr qmul_congr)
open GaussianTranslatedNonconstant (recode_eq)
open RationalMonicExactEmbeddingCap (polynomial subst_polynomial)
open RationalMonicConstantRows (constructed coincides)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def multiplies (A B C : PTm n) : Fm PTm n := .all
  (qmul (evaluate (Syn.shift A) (var 0)) (evaluate (Syn.shift B) (var 0)) ≐
    evaluate (Syn.shift C) (var 0))

ipra_subst multiplies [Syn.subst_shift,Syn.shift_subst]

def reduce (F m A a : PTm n) := reducedRemainder (polynomial F m) A m a

ipra_subst reduce [subst_polynomial,subst_reducedRemainder]

theorem code (F m A a B b : PTm n)
    (h : Γ ⊢[PRAAx] coincides (reduce F m A a) (reduce F m B b) m) :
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

private theorem combine (x y f q r u v : PTm n)
    (a : Γ ⊢[PRAAx] x ≐ qadd (qmul f q) u)
    (b : Γ ⊢[PRAAx] y ≐ qadd (qmul f r) v) :
    Γ ⊢[PRAAx] qadd x y ≐ qadd (qmul f (qadd q r)) (qadd u v) :=
  (qadd_congr a b).eqTrans ((qadd_associative _ _ _).eqSymm.eqTrans
    ((qadd_congr (qadd_swap_tail _ _ _) (.eqRefl _)).eqTrans
      ((qadd_associative _ _ _).eqTrans (qadd_congr (qmul_add _ _ _).eqSymm (.eqRefl _)))))

theorem addition (F m A B a : PTm n)
    (hm : Γ ⊢[PRAAx] le one m) (ha : Γ ⊢[PRAAx] length A ≐ succ a)
    (hb : Γ ⊢[PRAAx] length B ≐ succ a) :
    Γ ⊢[PRAAx] reduce F m (added A B (succ a)) a ≐ added (reduce F m A a) (reduce F m B a) m := by
  let P := polynomial F m
  let C := added A B (succ a)
  let Q := added (reducedQuotient P A m a) (reducedQuotient P B m a) (succ (succ a))
  let R := added (reduce F m A a) (reduce F m B a) m
  refine constructed GaussianRationalPolynomialBuffers.addBody GaussianRationalPolynomialBuffers.addBody
    (reduce F m C a) R m m _ _ (remainder_succ P C m a) (.eqRefl _) (.eqRefl _) ?_
  refine remainder_coefficients_unique_lengths P (reducedQuotient P C m a) Q (reduce F m C a) R
    m (succ a) (succ a) (monic_length _ _ _) (monic_head _ _ _) (quotient_length _ _ _ _)
    (added_length _ _ _) (remainder_length _ _ _ _) (added_length _ _ _) (remainder_canonical _ _ _ _)
    (added_canonical _ _ _) ?_
  unfold sameDecomposition
  ipra_enter with [hm,ha,hb] using [P,C,Q,R,subst_length,subst_reduce]
  ipra_scope z sh Δ shifting [F,m,A,B,a]
  let T := polynomial F' m'
  have sum := reduction_evaluation T (added A' B' (succ a')) m' a' z hm
    (monic_length _ _ _) (monic_head _ _ _) (added_length _ _ _)
  have x := reduction_evaluation T A' m' a' z hm (monic_length _ _ _) (monic_head _ _ _) ha
  have y := reduction_evaluation T B' m' a' z hm (monic_length _ _ _) (monic_head _ _ _) hb
  refine sum.eqSymm.eqTrans ((added_evaluation _ _ _ _ ha hb).eqTrans
    ((combine _ _ _ _ _ _ _ x y).eqTrans ?_))
  exact qadd_congr (qmul_congr (.eqRefl _)
    (added_evaluation _ _ _ _ (quotient_length _ _ _ _) (quotient_length _ _ _ _)).eqSymm)
    (added_evaluation _ _ _ _ (remainder_length _ _ _ _) (remainder_length _ _ _ _)).eqSymm

theorem plus {F m A B a U V : PTm n}
    (hm : Γ ⊢[PRAAx] le one m)
    (ha : Γ ⊢[PRAAx] length A ≐ succ a) (hb : Γ ⊢[PRAAx] length B ≐ succ a)
    (hu : Γ ⊢[PRAAx] length U ≐ succ a) (hv : Γ ⊢[PRAAx] length V ≐ succ a)
    (x : Γ ⊢[PRAAx] reduce F m A a ≐ reduce F m U a)
    (y : Γ ⊢[PRAAx] reduce F m B a ≐ reduce F m V a) :
    Γ ⊢[PRAAx] reduce F m (added A B (succ a)) a ≐ reduce F m (added U V (succ a)) a := by
  refine (addition _ _ _ _ _ hm ha hb).eqTrans ?_
  ipra_rw [x,y] using [subst_added]
  exact (addition _ _ _ _ _ hm hu hv).eqSymm

theorem multiply {F m A B a b U V : PTm n}
    (hm : Γ ⊢[PRAAx] le one m)
    (ha : Γ ⊢[PRAAx] length A ≐ succ a) (hb : Γ ⊢[PRAAx] length B ≐ succ b)
    (hu : Γ ⊢[PRAAx] length U ≐ succ a) (hv : Γ ⊢[PRAAx] length V ≐ succ b)
    (x : Γ ⊢[PRAAx] reduce F m A a ≐ reduce F m U a)
    (y : Γ ⊢[PRAAx] reduce F m B b ≐ reduce F m V b) :
    Γ ⊢[PRAAx] reduce F m (product A B a b) (a+b) ≐ reduce F m (product U V a b) (a+b) := by
  refine times hm ha hb (product_length _ _ _ _) hu hv (product_length _ _ _ _) ?_ ?_ x y
  · unfold multiplies
    ipra_enter with [ha,hb] using [subst_length]
    exact (product_evaluation _ _ _ _ _ ha hb).eqSymm
  · unfold multiplies
    ipra_enter with [hu,hv] using [subst_length]
    exact (product_evaluation _ _ _ _ _ hu hv).eqSymm

private theorem scalar (A s : PTm n) (hs : Γ ⊢[PRAAx] canonical s) :
    Γ ⊢[PRAAx] multiplies (singleton s) A (scaled A s) := by
  unfold multiplies
  ipra_enter with [hs]
  exact (qmul_congr ((singleton_evaluation _ _).eqTrans (recode_eq _ hs)) (.eqRefl _)).eqTrans
    (evaluation_linearity _ _ _).eqSymm

theorem scale {F m A U a s : PTm n}
    (hm : Γ ⊢[PRAAx] le one m) (hs : Γ ⊢[PRAAx] canonical s)
    (ha : Γ ⊢[PRAAx] length A ≐ succ a) (hu : Γ ⊢[PRAAx] length U ≐ succ a)
    (x : Γ ⊢[PRAAx] reduce F m A a ≐ reduce F m U a) :
    Γ ⊢[PRAAx] reduce F m (scaled A s) a ≐ reduce F m (scaled U s) a :=
  times (a := zero) (u := zero) hm (singleton_length s) ha ((scaled_length _ _).eqTrans ha)
    (singleton_length s) hu ((scaled_length _ _).eqTrans hu) (scalar A s hs) (scalar U s hs) (.eqRefl _) x

theorem congr {F m A B a b : PTm n} (h : Γ ⊢[PRAAx] A ≐ B) (e : Γ ⊢[PRAAx] a ≐ b) :
    Γ ⊢[PRAAx] reduce F m A a ≐ reduce F m B b := by
  ipra_congr (reduce (var 0) (var 1) (var 2) (var 3) : PTm 4)
    with [.eqRefl F,.eqRefl m,h,e] using [subst_reduce]

#print axioms code
#print axioms multiplication
#print axioms times
#print axioms addition
#print axioms plus
#print axioms multiply
#print axioms scale
#print axioms congr

end LeanProofs.IPRA.Analysis.RationalMonicResidues
