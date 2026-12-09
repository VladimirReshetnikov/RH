import IPRADerivations.AnalyticNumberTheory.GRH.Completion.CyclotomicCompositeStage
import IPRADerivations.Analysis.RationalArithmetic.Powers.GaussianPowers.GaussianRationalRoundedPower
import IPRADerivations.Analysis.LinearAlgebra.Matrices.GaussianRationalMatrixFiniteSums

/-!
# Unconditional list arithmetic, Bezout combinations, and zero remainders for any dividend

Lists are Gaussian coefficient lists (leading coefficient first) and `[A](z)` is the Horner value
`evaluate A z`. This module provides list operations whose values hold with no side condition:

* `mul A B`: the product of `A` and `B` (both padded by one leading zero, so that their lengths are
  positive); `[mul A B](z) = [A](z)·[B](z)`;
* `plus A B`: the sum (both padded to the longer length); `[plus A B](z) = [A](z) + [B](z)`;
* `neg A`: `[neg A](z) = −[A](z)`; `unit`: the constant one; `nil`: the constant zero.

Proved, for arbitrary Gaussian codes (`canonical` where stated):

* `peel_identity`: `(pq − 1) − p(q − 1) = p − 1`, and `step_identity`: `p(r − 1) + (p − 1) = pr − 1`;
* `bezout_transfer`: from `a·f + b·G = 1` and `G = f·x + h·y`, `(a + b·x)·f + (b·y)·h = 1`;
* `bezout_product`: from `u·f + v·s = 1` and `a·f + b·p = 1`,
  `(u + (v·s)·a)·f + (v·b)·(s·p) = 1`;
* `bezout_cofactor`: from `u·f + v·s = 1` and `s·c = f·h`, `c = f·(c·u + v·h)`;
* `zero_remainder_of_factor`: **if a dividend `S` (length `M+1`) equals `W·C` at every point, `W`
  monic of degree `e ≥ 1`, then the monic division of `S` by `W` leaves the zero remainder**
  (the version of `CyclotomicExactRemainder.zero_remainder_of_factor` for a general dividend).

Nothing is assumed beyond the displayed hypotheses.
-/

set_option autoImplicit false
set_option maxHeartbeats 400000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.CoprimeStagesLists

open_ipra
open LeanProofs.IPRA.Analysis
open GaussianRationalHorner (qzero qadd qmul evaluate canonical qadd_canonical qmul_canonical horner_canonical)
open GaussianRationalSyntheticDivision (qone qadd_congr qmul_congr qsub_congr qone_canonical qzero_add)
open GaussianRationalMetric (qsub qnegative qnegative_canonical qsub_canonical)
open GaussianRationalPolynomialBuffers (zeros leftPad added pad_length pad_evaluation added_evaluation
  zeros_evaluation)
open GaussianRationalMonicReduction (singleton singleton_length singleton_evaluation reducedQuotient
  reducedRemainder reduction_evaluation)
open GaussianRationalMonicRemainderUniqueness (sameDecomposition remainder_coefficients_unique_lengths)
open GaussianReciprocalHorner (qmul_associative qadd_commutative qmul_one_right)
open GaussianRationalPowerAlgebra (qmul_commutative qmul_shuffle)
open GaussianRationalSumAlgebra (qadd_associative)
open GaussianRationalCoefficientScaling (qmul_add)
open LeanProofs.IPRA.Foundations.MasterCertificate (entry)
open LeanProofs.IPRA.Foundations.SequenceComposition (length)

variable {n : ℕ} {Γ : List (Fm PTm n)}

/-! ### List operations -/

/-- The product list, after one leading zero on each factor. -/
def mul (A B : PTm n) : PTm n :=
  GaussianRationalPolynomialProduct.product (leftPad A one) (leftPad B one) (length A) (length B)

/-- The common length of `plus A B`: the longer of the two lengths. -/
def plusLength (A B : PTm n) : PTm n := length A + monus (length B) (length A)

/-- The sum list, both summands padded to the longer length. -/
def plus (A B : PTm n) : PTm n :=
  added (leftPad A (monus (length B) (length A))) (leftPad B (monus (length A) (length B))) (plusLength A B)

/-- The negated list. -/
def neg (A : PTm n) : PTm n := GaussianRationalGridCoefficientEquality.negativePolynomial A

/-- The constant one. -/
def unit : PTm n := singleton qone

/-- The constant zero. -/
def nil : PTm n := zeros one

ipra_subst mul
ipra_subst plusLength
ipra_subst plus
ipra_subst neg
ipra_subst unit
ipra_subst nil

/-! ### Values -/

theorem pad_one_length (A : PTm n) : Γ ⊢[PRAAx] length (leftPad A one) ≐ succ (length A) :=
  (pad_length A one).eqTrans (by ipra_ring)

theorem mul_value (A B z : PTm n) :
    Γ ⊢[PRAAx] evaluate (mul A B) z ≐ qmul (evaluate A z) (evaluate B z) :=
  (GaussianRationalPolynomialProduct.product_evaluation _ _ _ _ z (pad_one_length A) (pad_one_length B)).eqTrans
    (qmul_congr (pad_evaluation A one z) (pad_evaluation B one z))

theorem plus_left_length (A B : PTm n) :
    Γ ⊢[PRAAx] length (leftPad A (monus (length B) (length A))) ≐ plusLength A B :=
  (pad_length _ _).eqTrans (add_comm _ _)

theorem plus_right_length (A B : PTm n) :
    Γ ⊢[PRAAx] length (leftPad B (monus (length A) (length B))) ≐ plusLength A B := by
  refine (pad_length _ _).eqTrans ?_
  refine .orE (le_total (length A) (length B)) ?_ ?_
  · -- `|A| ≤ |B|`: the right summand is not padded
    have h0 : le (length A) (length B) :: Γ ⊢[PRAAx] monus (length A) (length B) ≐ zero := Prf.hyp0
    exact (congrAdd h0 (.eqRefl _)).eqTrans ((zero_add _).eqTrans (eq_add_of_le Prf.hyp0))
  · -- `|B| ≤ |A|`: the left summand is not padded
    have h0 : le (length B) (length A) :: Γ ⊢[PRAAx] monus (length B) (length A) ≐ zero := Prf.hyp0
    exact (add_comm _ _).eqTrans ((eq_add_of_le Prf.hyp0).eqSymm.eqTrans
      ((add_zero _).eqSymm.eqTrans (congrAdd (.eqRefl _) h0.eqSymm)))

theorem plus_value (A B z : PTm n) :
    Γ ⊢[PRAAx] evaluate (plus A B) z ≐ qadd (evaluate A z) (evaluate B z) :=
  (added_evaluation _ _ _ z (plus_left_length A B) (plus_right_length A B)).eqTrans
    (qadd_congr (pad_evaluation _ _ z) (pad_evaluation _ _ z))

theorem neg_value (A z : PTm n) : Γ ⊢[PRAAx] evaluate (neg A) z ≐ qnegative (evaluate A z) :=
  GaussianRationalGridCoefficientEquality.negative_evaluation A z

theorem unit_value (z : PTm n) : Γ ⊢[PRAAx] evaluate (unit : PTm n) z ≐ qone :=
  (singleton_evaluation qone z).eqTrans (GaussianTranslatedNonconstant.recode_eq _ qone_canonical)

theorem nil_value (z : PTm n) : Γ ⊢[PRAAx] evaluate (nil : PTm n) z ≐ qzero := zeros_evaluation one z

theorem value_canonical (A z : PTm n) : Γ ⊢[PRAAx] canonical (evaluate A z) := horner_canonical _ _ _

/-! ### Ring rearrangements -/

theorem mul_right_distrib (a b c : PTm n) :
    Γ ⊢[PRAAx] qmul (qadd a b) c ≐ qadd (qmul a c) (qmul b c) :=
  (qmul_commutative _ _).eqTrans ((qmul_add c a b).eqTrans
    (qadd_congr (qmul_commutative _ _) (qmul_commutative _ _)))

theorem mul_left_comm (a b c : PTm n) : Γ ⊢[PRAAx] qmul a (qmul b c) ≐ qmul b (qmul a c) :=
  (qmul_associative a b c).eqSymm.eqTrans
    ((qmul_congr (qmul_commutative a b) (.eqRefl _)).eqTrans (qmul_associative b a c))

/-- `(a·b)·c = a·(c·b)`. -/
theorem mul_assoc_swap (a b c : PTm n) : Γ ⊢[PRAAx] qmul (qmul a b) c ≐ qmul a (qmul c b) :=
  (qmul_associative a b c).eqTrans (qmul_congr (.eqRefl _) (qmul_commutative b c))

theorem mul_negative (h w : PTm n) : Γ ⊢[PRAAx] qmul h (qnegative w) ≐ qnegative (qmul h w) :=
  (qmul_congr (.eqRefl _) (GaussianRationalMatrixFiniteSums.negative_as_minusOne w)).eqTrans
    ((mul_left_comm _ _ _).eqTrans (GaussianRationalMatrixFiniteSums.negative_as_minusOne _).eqSymm)

theorem add_negative_self (x : PTm n) : Γ ⊢[PRAAx] qadd x (qnegative x) ≐ qzero :=
  GaussianCoefficientNormOrder.qsub_self x

/-- `p(r − 1) + (p − 1) = pr − 1`. -/
theorem step_identity (p r : PTm n) (hp : Γ ⊢[PRAAx] canonical p) :
    Γ ⊢[PRAAx] qadd (qmul p (qsub r qone)) (qsub p qone) ≐ qsub (qmul p r) qone := by
  have h1 : Γ ⊢[PRAAx] qmul p (qsub r qone) ≐ qadd (qmul p r) (qnegative p) :=
    (GaussianRationalRoundedPower.multiplication_difference p r qone).eqSymm.eqTrans
      (qsub_congr (.eqRefl _) (qmul_one_right p hp))
  have inner : Γ ⊢[PRAAx] qadd (qnegative p) (qadd p (qnegative qone)) ≐ qnegative qone :=
    (qadd_associative _ _ _).eqSymm.eqTrans
      ((qadd_congr ((qadd_commutative _ _).eqTrans (add_negative_self p)) (.eqRefl _)).eqTrans
        (qzero_add _ (qnegative_canonical _)))
  exact (qadd_congr h1 (.eqRefl _)).eqTrans ((qadd_associative _ _ _).eqTrans (qadd_congr (.eqRefl _) inner))

/-- `(pq − 1) − p(q − 1) = p − 1`. -/
theorem peel_identity (p q : PTm n) (hp : Γ ⊢[PRAAx] canonical p) :
    Γ ⊢[PRAAx] qadd (qsub (qmul p q) qone) (qnegative (qmul p (qsub q qone))) ≐ qsub p qone :=
  (qadd_congr (step_identity p q hp).eqSymm (.eqRefl _)).eqTrans
    (GaussianRationalSyntheticDivision.qadd_sub_cancel _ _ (qsub_canonical _ _))

/-- `(p − 1)·(p·S + 1) = p·r − 1` from `(p − 1)·S = r − 1`. -/
theorem geometric_step (p r S : PTm n) (hp : Γ ⊢[PRAAx] canonical p)
    (hS : Γ ⊢[PRAAx] qmul (qsub p qone) S ≐ qsub r qone) :
    Γ ⊢[PRAAx] qmul (qsub p qone) (qadd (qmul p S) qone) ≐ qsub (qmul p r) qone :=
  (qmul_add _ _ _).eqTrans ((qadd_congr ((mul_left_comm _ _ _).eqTrans (qmul_congr (.eqRefl _) hS))
    (qmul_one_right _ (qsub_canonical _ _))).eqTrans (step_identity p r hp))

/-! ### Bezout combinations -/

/-- **Transfer.** From `a·f + b·G = 1` and `G = f·x + h·y`: `(a + b·x)·f + (b·y)·h = 1`. -/
theorem bezout_transfer {a b f G h x y : PTm n} (h1 : Γ ⊢[PRAAx] qadd (qmul a f) (qmul b G) ≐ qone)
    (h2 : Γ ⊢[PRAAx] G ≐ qadd (qmul f x) (qmul h y)) :
    Γ ⊢[PRAAx] qadd (qmul (qadd a (qmul b x)) f) (qmul (qmul b y) h) ≐ qone := by
  have s1 : Γ ⊢[PRAAx] qmul (qadd a (qmul b x)) f ≐ qadd (qmul a f) (qmul b (qmul f x)) :=
    (mul_right_distrib _ _ _).eqTrans (qadd_congr (.eqRefl _) (mul_assoc_swap _ _ _))
  have s2 : Γ ⊢[PRAAx] qmul (qmul b y) h ≐ qmul b (qmul h y) := mul_assoc_swap _ _ _
  exact (qadd_congr s1 s2).eqTrans ((qadd_associative _ _ _).eqTrans
    ((qadd_congr (.eqRefl _) ((qmul_add _ _ _).eqSymm.eqTrans (qmul_congr (.eqRefl _) h2.eqSymm))).eqTrans h1))

/-- **Product.** From `u·f + v·s = 1` and `a·f + b·p = 1`: `(u + (v·s)·a)·f + (v·b)·(s·p) = 1`. -/
theorem bezout_product {u v f s a b p : PTm n} (h1 : Γ ⊢[PRAAx] qadd (qmul u f) (qmul v s) ≐ qone)
    (h2 : Γ ⊢[PRAAx] qadd (qmul a f) (qmul b p) ≐ qone) :
    Γ ⊢[PRAAx] qadd (qmul (qadd u (qmul (qmul v s) a)) f) (qmul (qmul v b) (qmul s p)) ≐ qone := by
  have s1 : Γ ⊢[PRAAx] qmul (qadd u (qmul (qmul v s) a)) f ≐
      qadd (qmul u f) (qmul (qmul v s) (qmul a f)) :=
    (mul_right_distrib _ _ _).eqTrans (qadd_congr (.eqRefl _) (qmul_associative _ _ _))
  have s2 : Γ ⊢[PRAAx] qmul (qmul v b) (qmul s p) ≐ qmul (qmul v s) (qmul b p) := qmul_shuffle _ _ _ _
  have s3 : Γ ⊢[PRAAx] qadd (qmul (qmul v s) (qmul a f)) (qmul (qmul v s) (qmul b p)) ≐ qmul v s :=
    (qmul_add _ _ _).eqSymm.eqTrans ((qmul_congr (.eqRefl _) h2).eqTrans (qmul_one_right _ (qmul_canonical _ _)))
  exact (qadd_congr s1 s2).eqTrans ((qadd_associative _ _ _).eqTrans
    ((qadd_congr (.eqRefl _) s3).eqTrans h1))

/-- **Cofactor.** From `u·f + v·s = 1` and `s·c = f·h`: `c = f·(c·u + v·h)`. -/
theorem bezout_cofactor {u v f s c h : PTm n} (h1 : Γ ⊢[PRAAx] qadd (qmul u f) (qmul v s) ≐ qone)
    (h2 : Γ ⊢[PRAAx] qmul s c ≐ qmul f h) (hc : Γ ⊢[PRAAx] canonical c) :
    Γ ⊢[PRAAx] c ≐ qmul f (qadd (qmul c u) (qmul v h)) := by
  have a1 : Γ ⊢[PRAAx] qmul c (qmul u f) ≐ qmul f (qmul c u) :=
    (qmul_associative _ _ _).eqSymm.eqTrans (qmul_commutative _ _)
  have a2 : Γ ⊢[PRAAx] qmul c (qmul v s) ≐ qmul f (qmul v h) :=
    (mul_left_comm _ _ _).eqTrans ((qmul_congr (.eqRefl _) ((qmul_commutative _ _).eqTrans h2)).eqTrans
      (mul_left_comm _ _ _))
  exact (qmul_one_right c hc).eqSymm.eqTrans ((qmul_congr (.eqRefl _) h1.eqSymm).eqTrans
    ((qmul_add _ _ _).eqTrans ((qadd_congr a1 a2).eqTrans (qmul_add _ _ _).eqSymm)))

/-! ### Zero remainder for a general dividend -/

theorem decomposition_point (W C S e M z : PTm n) (he : Γ ⊢[PRAAx] le one e)
    (hW : Γ ⊢[PRAAx] length W ≐ succ e) (lead : Γ ⊢[PRAAx] entry W zero ≐ qone)
    (hS : Γ ⊢[PRAAx] length S ≐ succ M)
    (factor : Γ ⊢[PRAAx] evaluate S z ≐ qmul (evaluate W z) (evaluate C z)) :
    Γ ⊢[PRAAx] qadd (qmul (evaluate W z) (evaluate (reducedQuotient W S e M) z))
        (evaluate (reducedRemainder W S e M) z) ≐
      qadd (qmul (evaluate W z) (evaluate C z)) (evaluate (zeros e) z) :=
  (reduction_evaluation W S e M z he hW lead hS).eqSymm.eqTrans
    (factor.eqTrans ((GaussianReciprocalHorner.qadd_zero_right _ (qmul_canonical _ _)).eqSymm.eqTrans
      (qadd_congr (.eqRefl _) (zeros_evaluation e z).eqSymm)))

theorem same_decomposition (W C S e M : PTm n) (he : Γ ⊢[PRAAx] le one e)
    (hW : Γ ⊢[PRAAx] length W ≐ succ e) (lead : Γ ⊢[PRAAx] entry W zero ≐ qone)
    (hS : Γ ⊢[PRAAx] length S ≐ succ M)
    (factor : Γ ⊢[PRAAx] .all (evaluate (Syn.shift S) (var 0) ≐
      qmul (evaluate (Syn.shift W) (var 0)) (evaluate (Syn.shift C) (var 0)))) :
    Γ ⊢[PRAAx] sameDecomposition W (reducedQuotient W S e M) C (reducedRemainder W S e M) (zeros e) := by
  have point := factor.allOpen
  unfold sameDecomposition
  ipra_enter with [he, hW, lead, hS]
  exact decomposition_point (Syn.shift W) (Syn.shift C) (Syn.shift S) (Syn.shift e) (Syn.shift M) (var 0)
    he hW lead hS point

/-- **Zero remainder from a factorization of a general dividend.** -/
theorem zero_remainder_of_factor (W C S e c M : PTm n) (he : Γ ⊢[PRAAx] le one e)
    (hW : Γ ⊢[PRAAx] length W ≐ succ e) (lead : Γ ⊢[PRAAx] entry W zero ≐ qone)
    (hC : Γ ⊢[PRAAx] length C ≐ succ c) (hS : Γ ⊢[PRAAx] length S ≐ succ M)
    (factor : Γ ⊢[PRAAx] .all (evaluate (Syn.shift S) (var 0) ≐
      qmul (evaluate (Syn.shift W) (var 0)) (evaluate (Syn.shift C) (var 0)))) :
    Γ ⊢[PRAAx] reducedRemainder W S e M ≐ zeros e :=
  CyclotomicExactRemainder.sequence_ext _ _ e _ _ (reducedRemainder W S e M) (zeros e)
    (GaussianRationalMonicReduction.remainder_succ W S e M) (.eqRefl _)
    (remainder_coefficients_unique_lengths W (reducedQuotient W S e M) C
      (reducedRemainder W S e M) (zeros e) e (succ M) c hW lead
      (GaussianRationalMonicReduction.quotient_length _ _ _ _) hC
      (GaussianRationalMonicReduction.remainder_length _ _ _ _) (GaussianRationalPolynomialBuffers.zeros_length e)
      (GaussianRationalMonicReduction.remainder_canonical _ _ _ _)
      (GaussianRationalMonicReduction.zeros_canonical e)
      (same_decomposition W C S e M he hW lead hS factor))

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.CoprimeStagesLists
