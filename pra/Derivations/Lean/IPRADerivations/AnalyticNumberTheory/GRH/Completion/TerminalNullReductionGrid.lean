import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullReductionWord
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullProjectionCoefficient

/-! Insert the common factor and project each product term onto the output coordinate. -/

set_option autoImplicit false
set_option maxHeartbeats 2500000
set_option maxRecDepth 7000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.FamilyNetwork

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.ConciseIPRA
open LeanProofs.IPRA.Foundations.ModelCompleteness (PRAModel)
open LeanProofs.IPRA.Foundations.GeneratedModels (theory of_derivation)
open Primes (prime)
open GaussianRationalSyntheticBounds (natCode)
open RationalGaussianRealPart (embedBody)
open GaussianRationalPowerAlgebra (qmul_commutative)
open GaussianRationalFubini (columnBody column_entry)

variable {M : PRAModel} {x : M.V} (a : FamilyNetwork 1)
    (hp : prime a.p ∈ theory M x) (ok : a.valid (theory M x))
    (P b l v : PTm 1) (fit : a.fullFits v ∈ theory M x)

def retainedData :=
  pairT (projectData a.p a.degree a.S (succ P) a.Q (a.commonFactor (succ P) b)
    (a.retainedRows (succ P) v)) l

include hp ok fit

theorem grid_term_agrees (t : PTm 1) :
    qAgrees a.p (succ (succ P))
      (inst2 (embedBody (natCode projectedTerm)) t (a.retainedData P b l v))
      (inst2 (columnBody (a.projectionGrid P b l)) t (pairT v (var 0))) ∈ theory M x := by
  apply of_derivation (ipra_uses [hp, a.word_weight_agrees hp ok (succ P) v t fit])
  rw [visible_body_at]
  have e := column_entry (Γ := []) (a.projectionGrid P b l) t v (var 0 : PTm 1)
  unfold projectionGrid outputWeights at e
  simp only [grid_sample_at, projection_weight_at, slot_inst] at e
  refine q_agree_congr ((visible_congr (projected_term_at _ _ _ _ _ _ _ _ _)).eqTrans
    ((visible_mul _ _).eqTrans (qmul_commutative _ _))).eqSymm e.wk.wk.eqSymm ?_
  exact q_agree_natural_qmul Prf.hyp0 (q_agree_self _ _ Prf.hyp0) Prf.hyp1

#print axioms grid_term_agrees

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.FamilyNetwork
