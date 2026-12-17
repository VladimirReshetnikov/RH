import IPRADerivations.Analysis.Polynomials.CompanionMatrices.RationalMonicConstantRows
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalIndexResidues

/-! Monic reduction commutes with pointwise addition of coefficient
buffers. Equality of the output codes is specific to the constructed
sequences, so this gives a quantifier-free invariant for partial sums. -/

set_option autoImplicit false
set_option maxHeartbeats 330000
set_option maxRecDepth 6500

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalIndexResidues

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.SequenceComposition (length subst_length)
open GaussianPolynomialMonicCompanion (monic_length monic_head)
open GaussianRationalCoefficientScaling (qmul_add)
open GaussianRationalHorner (qadd qmul)
open GaussianRationalMonicReduction (reducedQuotient reduction_evaluation
  remainder_canonical remainder_length quotient_length remainder_succ added_canonical)
open GaussianRationalMonicRemainderUniqueness (sameDecomposition remainder_coefficients_unique_lengths)
open GaussianRationalPolynomialBuffers (added added_length added_evaluation subst_added)
open GaussianRationalSumAlgebra (qadd_associative qadd_swap_tail)
open GaussianRationalSyntheticDivision (qadd_congr qmul_congr)
open RationalMonicExactEmbeddingCap (polynomial)
open RationalMonicConstantRows (constructed)

variable {n : ℕ} {Γ : List (Fm PTm n)}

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

#print axioms addition

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalIndexResidues
