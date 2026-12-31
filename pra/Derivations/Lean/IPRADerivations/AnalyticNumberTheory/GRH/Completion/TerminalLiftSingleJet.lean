import IPRADerivations.Analysis.RationalArithmetic.Distances.MetricTactics
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalLiftAggregate
import IPRADerivations.Core.SumTactics
import IPRADerivations.Foundations.GeneratedModels.EnterTactic
import IPRADerivations.Foundations.GeneratedModels.ProductPositive

/-! # One rational matrix per edge of the lift

The matrix applied in the recursion is also the matrix whose growth
we estimate. This leaves no local residual. Any approximation of the
underlying analytic kernel must still be accounted for in the growth
bound and in the comparison at the final observation. -/

set_option autoImplicit false
set_option maxHeartbeats 1600000
set_option maxRecDepth 29000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalLiftKernel.Program

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.GeneratedModels
  (Generated theory all_iff mem_and_iff mem_imp_iff product_positive)
open LeanProofs.IPRA.Foundations.ModelCompleteness (PRAModel)
open LeanProofs.IPRA.SumTactics (inst2_zero inst2_one)
open GaussianRationalMetric (comparison_of_cleared squared_tolerance_represents)
open RationalAlgebra (positive_product)
open RationalArgmin (rationalLE)
open RationalConvexSecants (multiply_natural_representation)
open RationalIntegerNormalization (normalize_preserves_value)
open TerminalGramProducer (ratio)
open TerminalLiftProduct (lower upper)
open TerminalLiftResidual (close norm)
open TerminalLiftTuple (count subst_count)
open private product from IPRADerivations.Analysis.LinearAlgebra.Gram.GaussianWeightedTriangle

variable {n : ℕ} {Γ : List (Fm PTm n)} (s : Program)

def singleJet : Program := {s with ideal := s.jet, err := zero, prec := one}

theorem single_local_error (x p j : PTm n) :
    Γ ⊢[PRAAx] s.singleJet.localError x p j := by
  simp only [localError,singleJet,inst2_zero,inst2_one]
  unfold close
  ipra_enter [_hi]
  exact MetricTactics.distance_refl_zero _

theorem single_accuracy (I D x j : PTm n)
    (hd : Γ ⊢[PRAAx] le one (inst2 s.den j x))
    (h : Γ ⊢[PRAAx] le one (lower s.den D j x)) :
    Γ ⊢[PRAAx] s.singleJet.accuracy I D x j := by
  simp only [accuracy,singleJet,inst2_zero,inst2_one]
  refine .andI hd (.andI (le_refl one) ?_)
  have gain := normalize_preserves_value (ZT.ofNat (inst2 s.num j x)) _ hd
  have prev := normalize_preserves_value (ZT.ofNat (upper s.num I j x)) _ h
  exact comparison_of_cleared _ _ _ _ _ _ (positive_product (le_refl one) (le_refl one))
    (positive_product hd h) (multiply_natural_representation (s.width x (succ j)) _ _ _
      (squared_tolerance_represents zero one (le_refl one))) (product gain prev)
    (le_congr (by ipra_ring) (.eqRefl _) (zero_le _))

theorem single_all_tuples {M : PRAModel} {z : M.V} {I D x m : PTm 1}
    (gen : Generated M z) (hD : le one D ∈ theory M z)
    (hc : le one (count s.radix x m) ∈ theory M z)
    (den : ∀ j, lt j m ∈ theory M z → le one (inst2 s.den j x) ∈ theory M z)
    (start : ∀ p, lt p (count s.radix x m) ∈ theory M z →
      rationalLE (norm (s.start x p) (s.width x zero) zero) (ratio I D) ∈ theory M z)
    (step : ∀ p, lt p (count s.radix x m) ∈ theory M z → ∀ j, lt j m ∈ theory M z →
      s.singleJet.growth x p j ∈ theory M z) :
    s.singleJet.allTuples I D x m ∈ theory M z := by
  rw [allTuples,mem_and_iff,mem_and_iff]
  refine ⟨hD,hc,?_⟩
  rw [all_iff gen]
  intro p
  simp only [Fm.subst_imp,subst_lt,subst_count,subst_stages,Syn.subst_var,Syn.inst_zero,
    Syn.subst_inst_shift,mem_imp_iff]
  intro hp
  rw [stages,mem_and_iff]
  refine ⟨start p hp,?_⟩
  ipra_model_enter gen [j,hj] using [Fm.subst_and,subst_accuracy,subst_growth,subst_localError,
    mem_and_iff]
  refine ⟨?_,step p hp j hj,?_⟩
  · have prefixBound := product_positive (M := M) (x := z) s.den j x fun i hi =>
      den i (ipra_fact [hi,hj] => le_trans hi (le_of_lt hj))
    ipra_derive [hd := den j hj,hD,prefixBound]
    exact s.single_accuracy I D x j hd (positive_product hD prefixBound)
  · ipra_derive []
    exact s.single_local_error x p j

#print axioms single_local_error
#print axioms single_accuracy
#print axioms single_all_tuples

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalLiftKernel.Program
