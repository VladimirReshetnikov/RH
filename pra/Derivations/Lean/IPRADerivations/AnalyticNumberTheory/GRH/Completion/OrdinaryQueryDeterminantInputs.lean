import IPRADerivations.AnalyticNumberTheory.GRH.Completion.OrdinaryQueryClearedValues
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.OrdinaryQuerySourceColumns
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.OrdinaryQuerySourceVolume

/-! # Sufficient determinant data for the ordinary endpoint

The frame estimate certifies the Gram norm is nonzero. The rational
product estimate certifies the same for the lift norm. The two norms,
dimensions and common clearing integer must satisfy the local tests
together. Existence of such data remains a hypothesis. -/

set_option autoImplicit false
set_option maxHeartbeats 4500000
set_option maxRecDepth 48000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.OrdinaryInvolutionBounded

open_ipra
open LeanProofs.IPRA.Analysis.RationalPrimeValuation (nonzero)
open LeanProofs.IPRA.Foundations.GeneratedModels (Generated theory mem_and_iff)
open LeanProofs.IPRA.Foundations.ModelCompleteness (PRAModel)
open RHEndpointUnit (cutoff)

def determinantInputs (u : PTm 1) :=
  let q := (ordinary u).actual cutoff u
  ∀ (M : PRAModel) (x : M.V), Generated M x → dominates M x →
    ∃ (r v e g y d : PTm 1),
      let w := clearingPair q r v e g y
      localInputs q r v e g y d (theory M x) ∧
      (∃ (weights : PTm 2) (L Y p a b c h : PTm 1),
        w.frameInputs q weights L Y p a b c h ∈ theory M x) ∧
      ∃ (i j G J : PTm 1), NormPair.sampleClocks q i j G ∈ theory M x ∧
        le (num 192) J ∈ theory M x ∧ w.sourceVolume q i j G J ∈ theory M x

theorem cleared_of_determinants (u : PTm 1) (inputs : determinantInputs u) : clearedNorms u := by
  intro M x gen dom
  let q := (ordinary u).actual cutoff u
  obtain ⟨r,v,e,g,y,d,loc,⟨weights,L,Y,p,a,b,c,h,frame⟩,i,j,G,J,clocks,high,vol⟩ :=
    inputs M x gen dom
  let w := clearingPair q r v e g y
  have guard : q.supplyGuard q.tailOrder ∈ theory M x := dom.ordinary_supply u
  have hN : ([] : List (Fm PTm 1)) ⊢[PRAAx] le (num 100) q.N := le_add_left _ _
  have ⟨hr,rv,_,he,_⟩ := loc
  have norms : (nonzero g ⋏ w.factors.gramBound q) ∈ theory M x := by
    ipra_derive [guard,hr,rv,he,frame]
    have gram := w.estimate_of_columns q weights L Y p a b c h hN guard he (le_trans hr rv) rv frame
    exact .andI gram.andE₁ (w.gram_of_estimate q (w.framePrice q) guard gram.andE₂)
  have lifts : (nonzero y ⋏ w.volumeTest q (w.volumeCeiling q)) ∈ theory M x := by
    ipra_derive [guard,hr,rv,he,clocks,high,vol]
    have hy := w.source_positive q i j G J guard vol
    exact .andI hy (w.volume_of_source q i j G J hN guard he (le_trans hr rv) hy clocks high vol)
  obtain ⟨hg,gram⟩ := mem_and_iff.mp norms
  obtain ⟨hy,volume⟩ := mem_and_iff.mp lifts
  exact ⟨r,v,e,g,y,d,w.volumeCeiling q,⟨hg,hy,loc⟩,gram,volume⟩

theorem rh_of_determinants_at_cutoff (inputs : determinantInputs cutoff) : RHDerivable :=
  rh_of_cleared_at_cutoff (cleared_of_determinants cutoff inputs)

#print axioms cleared_of_determinants
#print axioms rh_of_determinants_at_cutoff

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.OrdinaryInvolutionBounded
