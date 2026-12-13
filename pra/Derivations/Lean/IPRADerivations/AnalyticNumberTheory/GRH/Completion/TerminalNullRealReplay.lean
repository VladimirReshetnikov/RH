import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullRealMaskedSlot
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullColumnComparison

/-! The zero series coefficient is supplied by the empty expansion.
Specialize the index masking operation to the replay relation in
an arbitrary generated arithmetic model. -/

set_option autoImplicit false
set_option maxHeartbeats 1500000
set_option maxRecDepth 6800

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.FamilyNetwork

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.ConciseIPRA
open LeanProofs.IPRA.Foundations.ModelCompleteness (PRAModel)
open TerminalModelGuard (theory maximal)
open TerminalContext (Uses close)
open TerminalRateAccount (prepend item)
open RationalGaussianEmbedding (scalarZero)
open GaussianRationalHorner (qzero)
open TerminalJetDivisibility (coefficient)
open TerminalFillingTraceLabelCounts (traceHeightSum)

variable {M : PRAModel} {x : M.V} (a : FamilyNetwork 1) (D I H : PTm 1)

private theorem trans_mem {y z w : PTm 1} (h : (y ≐ z) ∈ theory M x) (e : (z ≐ w) ∈ theory M x) :
    (y ≐ w) ∈ theory M x := by
  have use := prepend h (prepend e (by simp [Uses] : Uses (theory M x) []))
  exact close (maximal M x) use ((item use 0).eqTrans (item use 1))

theorem replayed_change {y z : PTm 1} (h : (y ≐ z) ∈ theory M x)
    (r : a.replayedCoefficient D I (theory M x) H z) :
    a.replayedCoefficient D I (theory M x) H y := by
  obtain ⟨L,X,T,outer,eq⟩ := r
  refine ⟨L,X,T,outer,?_⟩
  rcases eq with raw | ⟨R,edited⟩
  · exact Or.inl (trans_mem h raw)
  exact Or.inr ⟨R,trans_mem h edited⟩

theorem replayed_scalar_zero :
    a.replayedCoefficient D I (theory M x) H scalarZero := by
  have nil : Uses (theory M x) [] := by simp [Uses]
  refine ⟨zero,zero,zero,?_,Or.inl ?_⟩
  · intro i hi
    have use := prepend hi nil
    exact False.elim ((maximal M x).1 use (lt_zero_absurd _ (item use 0)))
  exact close (maximal M x) nil (RationalGaussianRealPart.rational_sum_zero _ _).eqSymm

theorem replayed_supported (q t : PTm 1)
    (h : (q ≐ qzero) ∉ theory M x → a.replayedCoefficient D I (theory M x) H t) :
    a.replayedCoefficient D I (theory M x) H (supportedScalar q t) := by
  have nil : Uses (theory M x) [] := by simp [Uses]
  by_cases active : (q ≐ qzero) ∈ theory M x
  · have use := prepend active nil
    have eq := close (maximal M x) use (supported_scalar_zero (q := q) (item use 0) t)
    exact replayed_change a D I H eq (replayed_scalar_zero a D I H)
  · have absent : neg (q ≐ qzero) ∈ theory M x := active
    have use := prepend absent nil
    have eq := close (maximal M x) use (supported_scalar_live (q := q) (item use 0) t)
    exact replayed_change a D I H eq (h active)

#print axioms replayed_change
#print axioms replayed_scalar_zero
#print axioms replayed_supported

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.FamilyNetwork
