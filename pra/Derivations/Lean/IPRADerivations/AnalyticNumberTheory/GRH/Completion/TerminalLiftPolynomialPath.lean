import IPRADerivations.Analysis.Polynomials.CompanionMatrices.RationalMonicMatrixApproximation
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalLiftKernel
import IPRADerivations.Foundations.GeneratedModels.EnterTactic

/-! # Computing a polynomial column for one ordered path

Use the actual starting column and the sampled matrix on each edge.
After those local comparisons the polynomial recurrence accounts for
all products and reductions on the path. -/

set_option autoImplicit false
set_option maxHeartbeats 2200000
set_option maxRecDepth 49000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalLiftKernel.Program

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.GeneratedModels (Generated theory)
open LeanProofs.IPRA.Foundations.MasterCertificate (entry)
open LeanProofs.IPRA.Foundations.ModelCompleteness (PRAModel)
open GaussianRationalHorner (evaluate)
open GaussianRationalMetric (bounded)
open GaussianRationalRightMapRank (subst_rightMap)
open RationalConstantEvaluation (evaluated)
open RationalMonicEulerQuotient (original)
open RationalMonicMatrixTerms (matrixAt loopPrecision loopDemand transition subst_transition transitions loop_error)
open TerminalLiftResidual (close subst_close)
open TerminalRowGramVariation (entriesClose subst_entriesClose)

variable {n : ℕ} {Γ : List (Fm PTm n)} (s : Program)

private def edgeBody : PTm 2 := s.matrix s.jet (fstT (var 1)) (sndT (var 1)) (var 0)
private def vectorBody : PTm 2 := s.value (fstT (var 1)) (sndT (var 1)) (var 0)

private theorem edge_read (x p j : PTm n) :
    Γ ⊢[PRAAx] inst2 s.edgeBody j (pairT x p) ≐ s.matrix s.jet x p j := by
  ipra_eval [edgeBody,subst_matrix]

private theorem vector_read (x p j : PTm n) :
    Γ ⊢[PRAAx] inst2 s.vectorBody j (pairT x p) ≐ s.value x p j := by
  ipra_eval [vectorBody,subst_value]

theorem polynomial_transition (x p F m W A H R t D w j : PTm n)
    (h : Γ ⊢[PRAAx] entry W j ≐ s.width x j)
    (h' : Γ ⊢[PRAAx] entry W (succ j) ≐ s.width x (succ j))
    (near : Γ ⊢[PRAAx] entriesClose (matrixAt (entry A j) (entry W (succ j)) (entry W j) m w)
      (s.matrix s.jet x p j) (entry W (succ j)) (entry W j) one (loopPrecision F m W A H R t D j)) :
    Γ ⊢[PRAAx] transition s.edgeBody s.vectorBody F m W A H R t D w (pairT x p) j := by
  refine .andI ?_ ?_
  · ipra_rw [s.edge_read] using [subst_entriesClose]
    exact near
  · ipra_rw [s.vector_read x p (succ j),s.edge_read,s.vector_read,h,h'] using [subst_rightMap]
    exact s.advance x p j

variable {M : PRAModel} {z : M.V} (x p F m W A H R t D w U : PTm 1)

theorem polynomial_path (gen : Generated M z)
    (hm : le one m ∈ theory M z) (hd : le one D ∈ theory M z)
    (hu : le (loopDemand F m W A H R t D) U ∈ theory M z)
    (hw : bounded w R one ∈ theory M z)
    (root : bounded (evaluate (original F m) w) one U ∈ theory M z)
    (dims : ∀ j, le j t ∈ theory M z → (entry W j ≐ s.width x j) ∈ theory M z)
    (init : close (evaluated H (entry W zero) m w) (s.start x p) (entry W zero)
      zero zero one (loopPrecision F m W A H R t D zero) ∈ theory M z)
    (near : ∀ j, lt j t ∈ theory M z →
      entriesClose (matrixAt (entry A j) (entry W (succ j)) (entry W j) m w) (s.matrix s.jet x p j)
        (entry W (succ j)) (entry W j) one (loopPrecision F m W A H R t D j) ∈ theory M z) :
    close (evaluated (RationalMonicMatrixTerms.iterate F m W A H t) (entry W t) m w)
      (s.value x p t) (entry W t) zero zero one D ∈ theory M z := by
  have edges : transitions s.edgeBody s.vectorBody F m W A H R t D w (pairT x p) ∈ theory M z := by
    unfold transitions
    ipra_model_enter gen [j,hj] using [subst_transition]
    have hj' : le j t ∈ theory M z := ipra_fact [hj] => le_of_lt hj
    ipra_derive [a := dims j hj',b := dims (succ j) hj,e := near j hj]
    exact s.polynomial_transition x p F m W A H R t D w j a b e
  ipra_derive [hm,hd,hu,hw,root,init,edges]
  ipra_rw [← s.initial x p,← s.vector_read x p zero] at init using [subst_close]
  ipra_rw [← s.vector_read x p t] using [subst_close]
  exact loop_error s.edgeBody s.vectorBody F m W A H R t D w (pairT x p) U hm hd hu hw root init edges

#print axioms polynomial_transition
#print axioms polynomial_path

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalLiftKernel.Program
