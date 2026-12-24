import IPRADerivations.AnalyticNumberTheory.GRH.Completion.OrdinaryQueryDeterminantInputs
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.OrdinaryQueryIndependentColumns

/-! # A determinant criterion with common samples for the real estimates

The frame and the lift norm can use the same center and π samples.
Their three logarithmic bounds do not refer to the subsequent
determinant mesh. The local arithmetic conditions must hold for the
same rational norms. This is a sufficient criterion for derivability,
conditional on the existence of the stated data. -/

set_option autoImplicit false
set_option maxHeartbeats 3900000
set_option maxRecDepth 42000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.OrdinaryInvolutionBounded

open_ipra
open LeanProofs.IPRA.Foundations.GeneratedModels (Generated theory)
open LeanProofs.IPRA.Foundations.ModelCompleteness (PRAModel)
open OrdinaryInvolutionQueryRule (Request)
open RHEndpointUnit (cutoff)

def realInputs (q : Request) (w : NormPair) (Ω : Set (Fm PTm 1)) :=
  ∃ (weights : PTm 2) (L Y p a b c h i j G J : PTm 1),
    w.frameBounds q weights L Y p a b c h ∈ Ω ∧
    NormPair.sampleClocks q i j G ∈ Ω ∧ le (num 192) J ∈ Ω ∧
    NormPair.columnRatios q i j G a b c h ∈ Ω ∧ w.sourceVolume q i j G J ∈ Ω

def sourceInputs (u : PTm 1) :=
  let q := (ordinary u).actual cutoff u
  ∀ (M : PRAModel) (x : M.V), Generated M x → dominates M x →
    ∃ (r v e g y d : PTm 1),
      localInputs q r v e g y d (theory M x) ∧
      realInputs q (clearingPair q r v e g y) (theory M x)

theorem determinants_of_source (u : PTm 1) (inputs : sourceInputs u) : determinantInputs u := by
  intro M x gen dom
  let q := (ordinary u).actual cutoff u
  obtain ⟨r,v,e,g,y,d,loc,weights,L,Y,p,a,b,c,h,i,j,G,J,frame,clocks,high,prices,vol⟩ :=
    inputs M x gen dom
  let w := clearingPair q r v e g y
  refine ⟨r,v,e,g,y,d,loc,⟨weights,L,Y,p,a,b,c,h,?_⟩,i,j,G,J,clocks,high,vol⟩
  have guard : q.supplyGuard q.tailOrder ∈ theory M x := dom.ordinary_supply u
  have hN : ([] : List (Fm PTm 1)) ⊢[PRAAx] le (num 100) q.N := le_add_left _ _
  obtain ⟨hr,rv,_,he,_⟩ := loc
  ipra_derive [guard,hr,rv,he,frame,clocks,prices]
  exact w.frame_of_ratios q weights L Y p a b c h i j G hN guard he (le_trans hr rv) frame clocks prices

theorem rh_of_source_inputs_at_cutoff (inputs : sourceInputs cutoff) : RHDerivable :=
  rh_of_determinants_at_cutoff (determinants_of_source cutoff inputs)

#print axioms determinants_of_source
#print axioms rh_of_source_inputs_at_cutoff

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.OrdinaryInvolutionBounded
