import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalSelectedGramError
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.OrdinaryQuerySelectedNorms

/-! # Testing the ordinary column pools by traces

Each guarded instance may use either the two-moment inequality or
a bound on the scaled Gram error. The tests only supply the rank.
The cap and the budget refer to the same ordered list in either case. -/

set_option autoImplicit false
set_option maxHeartbeats 2400000
set_option maxRecDepth 8200

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.OrdinaryInvolutionBounded

open_ipra
open LeanProofs.IPRA.Analysis.RationalIndependentColumns
open RHEndpointUnit (cutoff)
open TerminalContext (Uses close)
open TerminalModelGuard (theory maximal)
open TerminalRateAccount (prepend item)

def traceNorms (y : PTm 1) : Prop :=
  poolNorms y fun Ω H W m k u =>
    (∃ B, momentTest H W B m k u ∈ Ω) ∨
    (∃ L s, gramTest H L W s m k u ∈ Ω)

theorem selected_of_trace_norms (y : PTm 1) (bound : traceNorms y) :
    selectedNorms y := by
  intro M x gen dom guard
  obtain ⟨B,H,W,k,h,v,a₁,d₁,a₂,d₂,α,β,arch,pos,rep,sym,piv,test,rest⟩ :=
    bound M x gen dom guard
  refine ⟨B,H,W,k,h,v,a₁,d₁,a₂,d₂,α,β,arch,pos,rep,sym,piv,?_,rest⟩
  have nil : Uses (theory M x) [] := by simp [Uses]
  rcases test with ⟨F,mom⟩ | ⟨L,s,err⟩
  · have ctx := prepend sym (prepend piv (prepend mom nil))
    exact close (maximal M x) ctx
      (rank_of_moments H W F _ k _ (item ctx 0) (item ctx 1) (item ctx 2))
  · have ctx := prepend sym (prepend piv (prepend err nil))
    exact close (maximal M x) ctx
      (rank_of_gram_error H L W s _ k _ (item ctx 0) (item ctx 1) (item ctx 2))

theorem rh_of_trace_norms_at_cutoff (h : traceNorms cutoff) : RHDerivable :=
  rh_of_selected_norms_at_cutoff (selected_of_trace_norms _ h)

theorem rh_of_trace_norms (first : traceNorms cutoff) (_second : traceNorms (two*cutoff)) :
    RHDerivable := rh_of_trace_norms_at_cutoff first

#print axioms selected_of_trace_norms
#print axioms rh_of_trace_norms_at_cutoff
#print axioms rh_of_trace_norms

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.OrdinaryInvolutionBounded
