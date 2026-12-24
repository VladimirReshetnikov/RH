import IPRADerivations.Analysis.RationalArithmetic.Distances.MetricTactics
import IPRADerivations.Analysis.RationalArithmetic.FiniteSums.RationalIdentities.RationalSumSegments
import IPRADerivations.Analysis.RationalArithmetic.Powers.GaussianPowers.GaussianRationalPowerDifference
import IPRADerivations.Analysis.RationalArithmetic.RationalDivision
import IPRADerivations.Foundations.GeneratedModels.BoundedTermInduction

/-! # Summing errors on consecutive pairs of rational terms

The two terms of each pair can cancel before the error is bounded.
The two sums may have different parameters and the first has an
arbitrary rational multiplier. -/

set_option autoImplicit false
set_option maxRecDepth 12000
set_option maxHeartbeats 1100000

namespace LeanProofs.IPRA.Analysis.RationalFiniteSum

open_ipra
open LeanProofs.IPRA.Foundations.ModelCompleteness (PRAModel)
open LeanProofs.IPRA.Foundations.GeneratedModels (theory)
open LeanProofs.IPRA.Foundations.GeneratedModels.TermHull (bounded_induction)
open GaussianRationalMetric (bounded subst_bounded)
open GaussianRationalPowerDifference (bounded_sum_one)
open GaussianRationalReciprocal (bound_congr)
open RationalAlgebra (add_congr add_associative multiply_congr multiply_add negative_add add_shuffle)
open RationalArithmetic (add multiply subst_multiply)
open RationalDivision (subtract subst_subtract subtract_congr subtract_self multiply_zero_right)
open RationalGaussianEmbedding (embed subst_embed embed_congr embed_add embed_zero scalarZero)
open RationalReciprocalPowerTail (zero_fraction)
open RationalSumSegments (sum_congr)

variable {n : ℕ} {Γ : List (Fm PTm n)}

private theorem empty_pairs (f : PTm 2) (x : PTm n) :
    Γ ⊢[PRAAx] sum f (zero*two) x ≐ scalarZero :=
  (sum_congr f (zero_mul two) (.eqRefl x)).eqTrans
    ((sum_zero f x).eqTrans zero_fraction.eqSymm)

theorem next_pair (f : PTm 2) (i x : PTm n) :
    Γ ⊢[PRAAx] sum f (succ i*two) x ≐ add (sum f (i*two) x)
      (add (inst2 f (i*two+zero) x) (inst2 f (i*two+one) x)) := by
  have len : Γ ⊢[PRAAx] succ i*two ≐ succ (succ (i*two)) := by ipra_ring
  refine (sum_congr f len (.eqRefl x)).eqTrans ((sum_succ f _ x).eqTrans ?_)
  refine (add_congr (sum_succ f _ x) (.eqRefl _)).eqTrans ((add_associative _ _ _).eqTrans ?_)
  exact add_congr (.eqRefl _) (add_congr (congrInst2 f (add_zero _).eqSymm (.eqRefl x))
    (congrInst2 f (succ_eq_add_one _) (.eqRefl x)))

private theorem split_error (c a b u v : PTm n) :
    Γ ⊢[PRAAx] subtract (multiply c (add a b)) (add u v) ≐
      add (subtract (multiply c a) u) (subtract (multiply c b) v) :=
  (add_congr (multiply_add c a b) (negative_add u v)).eqTrans (add_shuffle _ _ _ _)

theorem paired_bound {M : PRAModel} {z : M.V} (f g : PTm 2) (x y c N L : PTm 1)
    (pairs : ∀ i, lt i N ∈ theory M z →
      bounded (embed (subtract
        (multiply c (add (inst2 f (i*two+zero) x) (inst2 f (i*two+one) x)))
        (add (inst2 g (i*two+zero) y) (inst2 g (i*two+one) y)))) L one ∈ theory M z) :
    bounded (embed (subtract (multiply c (sum f (N*two) x)) (sum g (N*two) y)))
      (N*L) one ∈ theory M z := by
  let P := fun i => bounded (embed (subtract (multiply c (sum f (i*two) x))
    (sum g (i*two) y))) (i*L) one ∈ theory M z
  let φ : Fm PTm 2 := bounded (embed (subtract
    (multiply (Syn.shift c) (sum f (var 0*two) (Syn.shift x)))
    (sum g (var 0*two) (Syn.shift y)))) (var 0*Syn.shift L) one
  refine bounded_induction (M := M) (x := z) (P := P) (φ := φ) N (.qf trivial) ?_ ?_ ?_
  · intro i
    simp only [φ,P,subst_bounded,subst_embed,subst_subtract,subst_multiply,subst_sum,
      PTm.subst_mul,InductTactics.subst_two,InductTactics.subst_one,
      Syn.subst_var,Syn.inst_zero,Syn.subst_inst_shift]
  · unfold P
    ipra_derive []
    refine bound_congr ?_ (zero_mul L).eqSymm (.eqRefl _) MetricTactics.bounded_qzero
    refine Prf.eqSymm (Prf.eqTrans (embed_congr ?_) embed_zero)
    exact (subtract_congr ((multiply_congr (.eqRefl c) (empty_pairs f x)).eqTrans
      (multiply_zero_right c)) (empty_pairs g y)).eqTrans (subtract_self scalarZero)
  · intro i hi ih
    unfold P at ih ⊢
    ipra_derive [ih,pair := pairs i hi]
    refine bound_congr ?_ (succ_mul i L).eqSymm (.eqRefl _) (bounded_sum_one ih pair)
    refine Prf.eqSymm (Prf.eqTrans (embed_congr ?_) (embed_add _ _))
    exact (subtract_congr (multiply_congr (.eqRefl c) (next_pair f i x))
      (next_pair g i y)).eqTrans (split_error _ _ _ _ _)

#print axioms next_pair
#print axioms paired_bound

end LeanProofs.IPRA.Analysis.RationalFiniteSum
