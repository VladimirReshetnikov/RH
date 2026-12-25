import IPRADerivations.Analysis.RationalArithmetic.Distances.MetricTactics
import IPRADerivations.Analysis.RationalArithmetic.Embeddings.RationalGaussianRealPart
import IPRADerivations.Analysis.RationalArithmetic.Embeddings.RationalSignedInteger
import IPRADerivations.Analysis.RationalArithmetic.Powers.GaussianPowers.GaussianRationalPowerDifference
import IPRADerivations.Analysis.RationalArithmetic.RationalDivision
import IPRADerivations.Foundations.GeneratedModels.BoundedTermInduction

/-! # Error of a rational running total

Only the running total needs a fixed term for the induction test.
Its successive increments can be supplied separately at each index,
and a recoding of the new total does not affect the estimate. -/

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
open RationalAlgebra (add_congr multiply_congr multiply_add negative_add add_shuffle)
open RationalArgmin (rationalEq)
open RationalArithmetic (add multiply subst_multiply)
open RationalDivision (subtract subst_subtract subtract_congr subtract_self multiply_zero_right
  multiply_eq_zero_right multiply_rationalEq_congr rationalEq_refl)
open RationalGaussianEmbedding (embed subst_embed embed_congr embed_add embed_zero scalarZero)
open RationalGaussianRealPart (rational_sum_zero)
open RationalSignedInteger (natCode)

private theorem split_running_error {n : ℕ} {Γ : List (Fm PTm n)} (s t a b u v : PTm n) :
    Γ ⊢[PRAAx] subtract (multiply s (add a b)) (multiply t (add u v)) ≐
      add (subtract (multiply s a) (multiply t u)) (subtract (multiply s b) (multiply t v)) :=
  (subtract_congr (multiply_add _ _ _) (multiply_add _ _ _)).eqTrans
    ((add_congr (.eqRefl _) (negative_add _ _)).eqTrans (add_shuffle _ _ _ _))

/-- A uniform error H on each scaled increment gives an error of at most N H. -/
theorem running_error {M : PRAModel} {x : M.V} (T U : PTm 2) (X Y Q c H N : PTm 1)
    (V : PTm 1 → PTm 1)
    (h₀ : rationalEq (inst2 U zero Y) scalarZero ∈ theory M x)
    (step : ∀ j, lt j N ∈ theory M x →
      rationalEq (inst2 U (succ j) Y) (add (inst2 U j Y) (V j)) ∈ theory M x)
    (errors : ∀ j, lt j N ∈ theory M x → bounded (embed (subtract
      (multiply (natCode Q) (inst2 T j X)) (multiply (natCode c) (V j)))) H one ∈ theory M x) :
    bounded (embed (subtract (multiply (natCode Q) (sum T N X))
      (multiply (natCode c) (inst2 U N Y)))) (N*H) one ∈ theory M x := by
  let P := fun i => bounded (embed (subtract (multiply (natCode Q) (sum T i X))
    (multiply (natCode c) (inst2 U i Y)))) (i*H) one ∈ theory M x
  let φ : Fm PTm 2 := bounded (embed (subtract
    (multiply (Syn.shift (natCode Q)) (sum T (var 0) (Syn.shift X)))
    (multiply (Syn.shift (natCode c)) (inst2 U (var 0) (Syn.shift Y))))) (var 0*Syn.shift H) one
  refine bounded_induction (M := M) (x := x) (P := P) (φ := φ) N (.qf trivial) ?_ ?_ ?_
  · intro i
    simp only [φ,P,subst_bounded,subst_embed,subst_subtract,subst_multiply,subst_sum,
      subst_inst2,PTm.subst_mul,InductTactics.subst_one,Syn.subst_var,Syn.inst_zero,Syn.subst_inst_shift]
  · unfold P
    ipra_derive [h₀]
    refine bound_congr ?_ (zero_mul H).eqSymm (.eqRefl _) MetricTactics.bounded_qzero
    refine Prf.eqSymm (Prf.eqTrans (embed_congr ?_) embed_zero)
    exact (subtract_congr ((multiply_congr (.eqRefl _) (rational_sum_zero T X)).eqTrans
      (multiply_zero_right _)) (multiply_eq_zero_right h₀)).eqTrans (subtract_self scalarZero)
  · intro i hi ih
    unfold P at ih ⊢
    ipra_derive [ih,advance := step i hi,err := errors i hi]
    refine bound_congr ?_ (succ_mul i H).eqSymm (.eqRefl _) (bounded_sum_one ih err)
    refine Prf.eqSymm (Prf.eqTrans (embed_congr ?_) (embed_add _ _))
    exact (subtract_congr (multiply_congr (.eqRefl _) (sum_succ T i X))
      (multiply_rationalEq_congr (rationalEq_refl _) advance)).eqTrans (split_running_error _ _ _ _ _ _)

#print axioms running_error

end LeanProofs.IPRA.Analysis.RationalFiniteSum
