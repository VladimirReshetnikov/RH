import IPRADerivations.Analysis.LinearAlgebra.Gram.GaussianMatrixFit
import IPRADerivations.Analysis.RationalArithmetic.Distances.MetricTactics
import IPRADerivations.Foundations.GeneratedModels.EnterTactic

/-! Complete a frame comparison from its selected prefix when all the
remaining entries agree exactly in each row block. -/

set_option autoImplicit false
set_option maxHeartbeats 550000
set_option maxRecDepth 11000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalLatticeSample

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.GeneratedModels (Generated theory mem_or_iff of_derivation)
open LeanProofs.IPRA.Foundations.ModelCompleteness (PRAModel)
open GaussianPolynomialDeterminantTerms (cell subst_cell)
open GaussianRationalMetric (distanceBounded subst_distanceBounded)
open TerminalCrossStack (adjust subst_adjust)

variable {M : PRAModel} {z : M.V}

private theorem fit_by_block {left : Bool} {T Y b c k J R : PTm 1}
    (gen : Generated M z) (hb : le one b ∈ theory M z)
    (each : ∀ p l j, lt p c ∈ theory M z → lt l b ∈ theory M z → lt j k ∈ theory M z →
      lt (b*p+l) (b*c) ∈ theory M z →
      distanceBounded (adjust left (cell T (b*p+l) j)) (cell Y (b*p+l) j) J R ∈ theory M z) :
    fits left T Y (b*c) k J R ∈ theory M z := by
  unfold fits
  ipra_model_enter gen [i,hi] using [subst_fitRow]
  unfold fitRow
  ipra_model_enter gen [j,hj] using [subst_distanceBounded,subst_adjust,subst_cell]
  have hp := ipra_fact [hb,hi] => Division.quo_lt_of_lt_mul (Common.pos_of_one_le hb) hi
  have hl := ipra_fact [hb] => (div_mod_at (x := i) (Common.pos_of_one_le hb)).andE₂
  have e := ipra_fact [hb] => (div_mod_at (x := i) (Common.pos_of_one_le hb)).andE₁
  have row := ipra_fact [e,hi] => lt_congr e (.eqRefl _) hi
  ipra_derive [e,d := each (quo i b) (rem i b) j hp hl hj row]
  ipra_rw [e] using [subst_distanceBounded,subst_adjust,subst_cell]
  exact d

theorem fit_of_blocks (left : Bool) (T Y A B b c k : PTm 1) {J R : PTm 1}
    (gen : Generated M z) (hb : le one b ∈ theory M z)
    (h : fits left A B (b*c) k J R ∈ theory M z)
    (read : ∀ p l j, lt p c ∈ theory M z → lt l b ∈ theory M z → lt j k ∈ theory M z →
      (cell T (b*p+l) j ≐ cell A (b*p+l) j) ∈ theory M z ∧
      (cell Y (b*p+l) j ≐ cell B (b*p+l) j) ∈ theory M z) :
    fits left T Y (b*c) k J R ∈ theory M z := by
  refine fit_by_block gen hb ?_
  intro p l j hp hl hj hi
  obtain ⟨a,b'⟩ := read p l j hp hl hj
  ipra_derive [a,b',h,hi,hj]
  ipra_rw [a,b'] using [subst_distanceBounded,subst_adjust,subst_cell]
  exact fit_at left h hi hj

theorem fit_of_prefix (left : Bool) (T Y b c k r J R : PTm 1)
    (gen : Generated M z) (hb : le one b ∈ theory M z) (hr : le one R ∈ theory M z)
    (h : fits left T Y (b*c) r J R ∈ theory M z)
    (aux : ∀ p l j, lt p c ∈ theory M z → lt l b ∈ theory M z → lt j k ∈ theory M z →
      le r j ∈ theory M z → (adjust left (cell T (b*p+l) j) ≐ cell Y (b*p+l) j) ∈ theory M z) :
    fits left T Y (b*c) k J R ∈ theory M z := by
  refine fit_by_block gen hb ?_
  intro p l j hp hl hj hi
  rcases mem_or_iff.mp (of_derivation (M := M) (x := z) .nil (lt_or_le j r)) with sel | late
  · exact ipra_fact [h,hi,sel] => fit_at left h hi sel
  · ipra_derive [hr,e := aux p l j hp hl hj late]
    ipra_rw [e] using [subst_distanceBounded,subst_adjust,subst_cell]
    exact MetricTactics.distance_refl hr

#print axioms fit_by_block
#print axioms fit_of_blocks
#print axioms fit_of_prefix

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalLatticeSample
