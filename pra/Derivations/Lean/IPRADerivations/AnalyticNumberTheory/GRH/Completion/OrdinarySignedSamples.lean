import IPRADerivations.AnalyticNumberTheory.GRH.Completion.OrdinaryGeometrySamples
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalRateAccountMeasured

/-! Let the model supply signed prices with direct measurements. The volume ratio can now contribute the negative direction amount required by the long-form estimate. -/

set_option autoImplicit false
set_option maxHeartbeats 3150000
set_option maxRecDepth 7000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.OrdinaryInvolutionBounded

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.ModelCompleteness (PRAModel)
open TerminalModelGuard (theory maximal)
open TerminalContext (Uses close)
open TerminalRateAccount (prepend item Prices Tests)
open TerminalLatticeSample (OrbitSample identifies)
open NearRowsCofinal (cutoffCoordinate)
open TerminalGainCofinalSource (data)
open OrdinaryInvolutionQueryRule (Request)
open OrdinaryInvolutionQueryRule.Request (movingOrder)
open TerminalModelNumerals (Generated)
open RHEndpointUnit (cutoff)
open TerminalIndexCofinal (copiesAt)
open SpreadGreedyScalar (translates)

variable {Γ : List (Fm PTm 1)}

def signedSamples (y : PTm 1) : Prop :=
  let r := (ordinary y).actual cutoff y
  let s := r.movingInputs
  let t := movingOrder r.tailOrder
  ∀ (M : PRAModel) (x : M.V), Generated M x → dominates M x →
    let Ω := theory M x
    ∃ (p : OrbitSample s t) (C X word : PTm 1) (a : Prices),
      let q := (a.install p).configure C X
      identifies p C Ω ∧ q.tracks word X ∈ Ω ∧ a.measured q ∈ Ω ∧
      ∃ u : Tests s t Ω q (fieldPrime s t) (two*p.m) p.m,
        u.τ = translates s cutoffCoordinate t p.M p.a.columns p.m ∧
        u.costs (fieldDiscriminant s) (a.arch q) ∈ Ω

theorem cofinal_of_signed (y : PTm 1) (h : signedSamples y) : cofinalSamples y := by
  intro M x gen dom _
  let r := (ordinary y).actual cutoff y
  let s := r.movingInputs
  let t := movingOrder r.tailOrder
  obtain ⟨p,C,X,word,a,conj,minor,measured,u,ht,pay⟩ := h M x gen dom
  let q := (a.install p).configure C X
  have right : r.movingInputs.rightModulus = one := by
    simp only [OrdinaryInvolutionQueryRule.Request.movingInputs,NearRowsBlockGrid.liftInputs,
      OrdinaryInvolutionQueryRule.Request.queryPairedSource,NearRowsBlockGrid.lift,
      SignedGammaWindowSelection.Grid.scalarAt,one,PTm.subst_succ,PTm.subst_zero]
  have guard := dom.ordinary_supply y
  have win := dom.fieldWindow y p.M
  have use := prepend pay <| prepend u.orbit <| prepend u.hF <| prepend u.field <|
    prepend win <| prepend u.hM <| prepend guard (by simp [Uses] : Uses (theory M x) [])
  have ratio : le (two*p.m) (two*p.m) ∈ theory M x := close (maximal M x) use (le_refl _)
  have supply := item use 6
  have src := r.supply_sources r.tailOrder
  have bounds := field_of_supply r r.tailOrder (le_add_left _ _)
  refine a.calibrated p C X word (fieldPrime s t) ratio conj win minor measured u use ?_
  refine u.read_geometry (fieldDiscriminant s) (a.arch q) (query_modulus r) right
    src.wk.wk.wk.wk.wk.wk supply.andE₂.andE₂ supply.andE₂.andE₁ (item use 5)
    (.andI bounds.andE₁.wk.wk.wk.wk.wk.wk bounds.andE₂.andE₁.wk.wk.wk.wk.wk.wk)
    (item use 4) (item use 3) (item use 2) (item use 1) ?_ (item use 0)
  rw [ht]
  exact le_refl _

theorem rh_of_signed_samples (first : signedSamples cutoff) (second : signedSamples (two*cutoff)) :
    ([] : List (Fm PTm 0)) ⊢[PRAAx] Riemann.RiemannIPRA.RH :=
  rh_of_cofinal_samples (cofinal_of_signed _ first) (cofinal_of_signed _ second)

#print axioms cofinal_of_signed
#print axioms rh_of_signed_samples

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.OrdinaryInvolutionBounded
