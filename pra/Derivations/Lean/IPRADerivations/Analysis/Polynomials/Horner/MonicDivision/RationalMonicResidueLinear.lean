import IPRADerivations.Analysis.Polynomials.Horner.MonicDivision.RationalMonicResidueRing

/-! # Linearity of the monic remainder

An identity at every Gaussian argument gives an identity of the
computed residues. A constant multiple of the second input can
be added without increasing either polynomial degree bound. -/

set_option autoImplicit false
set_option maxHeartbeats 390000
set_option maxRecDepth 8200

namespace LeanProofs.IPRA.Analysis.RationalMonicResidues

open_ipra
open LeanProofs.IPRA.Foundations.SequenceComposition (length subst_length)
open GaussianPolynomialMonicCompanion (monic_length monic_head)
open GaussianRationalCoefficientScaling (scaled scaled_length evaluation_linearity qmul_add)
open GaussianRationalHorner (evaluate qadd qmul qzero)
open GaussianRationalMonicReduction (reducedQuotient reduction_evaluation
  remainder_canonical remainder_length quotient_length remainder_succ added_canonical zeros_canonical)
open GaussianRationalMonicRemainderUniqueness (sameDecomposition remainder_coefficients_unique_lengths)
open GaussianRationalPolynomialBuffers (added added_length added_evaluation
  zeros zeros_length zeros_evaluation zerosBody)
open GaussianRationalPowerAlgebra (qmul_commutative commute_nested)
open GaussianRationalSyntheticDivision (qadd_congr qmul_congr)
open RationalMonicExactEmbeddingCap (polynomial)
open RationalMonicConstantRows (constructed)
open private combine from IPRADerivations.Analysis.Polynomials.Horner.MonicDivision.RationalMonicResidueRing

variable {n : ℕ} {Γ : List (Fm PTm n)}

theorem reduce_zero (F m A a : PTm n) (hm : Γ ⊢[PRAAx] le one m)
    (ha : Γ ⊢[PRAAx] length A ≐ succ a)
    (h : Γ ⊢[PRAAx] .all (evaluate (Syn.shift A) (var 0) ≐ qzero)) :
    Γ ⊢[PRAAx] reduce F m A a ≐ zeros m := by
  refine constructed GaussianRationalPolynomialBuffers.addBody zerosBody _ _ m m _ _ (remainder_succ _ _ _ _) (.eqRefl _) (.eqRefl _) ?_
  refine RationalConstantRemainder.remainder_of_evaluation _ _ _ _ _ hm (monic_length _ _ _)
    (monic_head _ _ _) ha (zeros_length _) (zeros_canonical _) ?_
  ipra_enter
  exact h.allOpen.eqTrans (zeros_evaluation _ _).eqSymm

theorem linear_evaluation (A B s k z : PTm n) (ha : Γ ⊢[PRAAx] length A ≐ k)
    (hb : Γ ⊢[PRAAx] length B ≐ k) :
    Γ ⊢[PRAAx] evaluate (added A (scaled B s) k) z ≐
      qadd (evaluate A z) (qmul s (evaluate B z)) :=
  (added_evaluation _ _ _ _ ha ((scaled_length _ _).eqTrans hb)).eqTrans
    (qadd_congr (.eqRefl _) (evaluation_linearity _ _ _))

private theorem combine_scaled {x y f q r u v : PTm n} (s : PTm n)
    (a : Γ ⊢[PRAAx] x ≐ qadd (qmul f q) u)
    (b : Γ ⊢[PRAAx] y ≐ qadd (qmul f r) v) :
    Γ ⊢[PRAAx] qadd x (qmul y s) ≐
      qadd (qmul f (qadd q (qmul s r))) (qadd u (qmul s v)) :=
  combine _ _ _ _ _ _ _ a ((qmul_commutative _ _).eqTrans
    ((qmul_congr (.eqRefl _) b).eqTrans
      ((qmul_add _ _ _).eqTrans (qadd_congr (commute_nested _ _ _) (.eqRefl _)))))

theorem reduce_linear (F m A B C s a : PTm n) (hm : Γ ⊢[PRAAx] le one m)
    (ha : Γ ⊢[PRAAx] length A ≐ succ a) (hb : Γ ⊢[PRAAx] length B ≐ succ a)
    (hc : Γ ⊢[PRAAx] length C ≐ succ a)
    (h : Γ ⊢[PRAAx] .all (evaluate (Syn.shift C) (var 0) ≐
      qadd (evaluate (Syn.shift A) (var 0)) (qmul (evaluate (Syn.shift B) (var 0)) (Syn.shift s)))) :
    Γ ⊢[PRAAx] reduce F m C a ≐ added (reduce F m A a) (scaled (reduce F m B a) s) m := by
  let T := polynomial F m
  let Q := added (reducedQuotient T A m a) (scaled (reducedQuotient T B m a) s) (succ (succ a))
  let R := added (reduce F m A a) (scaled (reduce F m B a) s) m
  refine constructed GaussianRationalPolynomialBuffers.addBody GaussianRationalPolynomialBuffers.addBody (reduce F m C a) R m m _ _ (remainder_succ T C m a)
    (.eqRefl _) (.eqRefl _) ?_
  refine remainder_coefficients_unique_lengths T (reducedQuotient T C m a) Q _ R m (succ a) (succ a)
    (monic_length _ _ _) (monic_head _ _ _) (quotient_length _ _ _ _) (added_length _ _ _)
    (remainder_length _ _ _ _) (added_length _ _ _) (remainder_canonical _ _ _ _) (added_canonical _ _ _) ?_
  unfold sameDecomposition
  ipra_enter with [hm,ha,hb,hc] using [T,Q,R,subst_length,subst_reduce]
  ipra_scope z sh Δ shifting [F,m,A,B,C,s,a]
  let P := polynomial F' m'
  have x := reduction_evaluation P A' m' a' z hm (monic_length _ _ _) (monic_head _ _ _) ha
  have y := reduction_evaluation P B' m' a' z hm (monic_length _ _ _) (monic_head _ _ _) hb
  have c := reduction_evaluation P C' m' a' z hm (monic_length _ _ _) (monic_head _ _ _) hc
  refine c.eqSymm.eqTrans (h.allOpen.eqTrans ((combine_scaled s' x y).eqTrans ?_))
  exact qadd_congr (qmul_congr (.eqRefl _)
    (linear_evaluation _ _ _ _ _ (quotient_length _ _ _ _) (quotient_length _ _ _ _)).eqSymm)
    (linear_evaluation _ _ _ _ _ (remainder_length _ _ _ _) (remainder_length _ _ _ _)).eqSymm

#print axioms reduce_zero
#print axioms reduce_linear

end LeanProofs.IPRA.Analysis.RationalMonicResidues
