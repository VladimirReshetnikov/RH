import IPRADerivations.AnalyticNumberTheory.GRH.Completion.OrdinarySignedSamples
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalRateAccountGram

/-! A direct or coefficient bound for each scalar and either the direct Gram estimates or the ambient size estimate suffice for the signed sample criterion. -/

set_option autoImplicit false
set_option maxHeartbeats 1890000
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
open TerminalRateAccount (quoted entries determinants Exponents budget unitCost)
open PrimeRemainderCofinalPlaces (cutoffWithPlaces)

variable {Γ : List (Fm PTm 1)}

def coefficientSamples (y : PTm 1) : Prop :=
  let r := (ordinary y).actual cutoff y
  let s := r.movingInputs
  let t := movingOrder r.tailOrder
  ∀ (M : PRAModel) (x : M.V), Generated M x → dominates M x →
    let Ω := theory M x
    ∃ (p : OrbitSample s t) (C X word : PTm 1) (c : ZT 1) (g v : Exponents),
      let a := quoted p c g v
      let q := (a.install p).configure C X
      identifies p C Ω ∧ q.tracks word X ∈ Ω ∧ entries q g v ∈ Ω ∧
      (determinants q a ∈ Ω ∨ zle (budget q).covolume c ∈ Ω) ∧
      ∃ u : Tests s t Ω q (fieldPrime s t) (two*p.m) p.m,
        u.τ = translates s cutoffCoordinate t p.M p.a.columns p.m ∧
        u.costs (fieldDiscriminant s) (a.arch q) ∈ Ω

theorem signed_of_coefficients (y : PTm 1) (h : coefficientSamples y) : signedSamples y := by
  intro M x gen dom
  let r := (ordinary y).actual cutoff y
  let s := r.movingInputs
  let t := movingOrder r.tailOrder
  obtain ⟨p,C,X,word,c,g,v,conj,minor,fit,det,u,ht,pay⟩ := h M x gen dom
  let a := quoted p c g v
  let q := (a.install p).configure C X
  have use := prepend u.hM (prepend (dom.ordinary_supply y) (by simp [Uses] : Uses (theory M x) []))
  have src := r.supply_sources r.tailOrder
  have large := (item use 1).andE₂.andE₂
  have hd : le one (unitCost q) ∈ theory M x :=
    close (maximal M x) use (TerminalRateClearing.exact_scale s cutoffCoordinate t p.M
      src.andE₁.wk src.andE₂.wk
      (le_trans (le_add_right _ _) (le_trans (le_add_right _ _) large)) (item use 0)).andE₁
  have sides : determinants q a ∈ theory M x := det.elim id (u.determinants_of_size gen a hd)
  exact ⟨p,C,X,word,a,conj,minor,(TerminalRateAccount.measured_iff (p := q) c g v).mpr ⟨fit,sides⟩,u,ht,pay⟩

theorem rh_of_coefficient_samples (first : coefficientSamples cutoff)
    (second : coefficientSamples (two*cutoff)) :
    ([] : List (Fm PTm 0)) ⊢[PRAAx] Riemann.RiemannIPRA.RH :=
  rh_of_signed_samples (signed_of_coefficients _ first) (signed_of_coefficients _ second)

#print axioms signed_of_coefficients
#print axioms rh_of_coefficient_samples

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.OrdinaryInvolutionBounded
