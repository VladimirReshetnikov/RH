import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalPrimeRecurrencePlaces
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.OrdinaryLocalSamples

/-! Verify the gain-source hypotheses at the ordinary queries. On the assigned rows and the computed translate count, the required local probe follows from the extremal coefficient divisibilities. -/

set_option autoImplicit false
set_option maxHeartbeats 1600000
set_option maxRecDepth 7000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.OrdinaryInvolutionBounded

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.ModelCompleteness (PRAModel)
open LeanProofs.IPRA.DiophantineNumberTheory.Coprime (dvd_of_eq')
open TerminalModelGuard (theory maximal)
open TerminalContext (Uses close)
open TerminalRateAccount (prepend item row)
open TerminalLatticeSample (OrbitSample localCheck fieldInput)
open NearRowsCofinal (cutoffCoordinate)
open TerminalGainCofinalSource (data cofinal_ready ready)
open TerminalStandardTail (valid)
open TerminalGainPrice (at_variable)
open OrdinaryInvolutionQueryRule (Request)
open OrdinaryInvolutionQueryRule.Request (movingOrder)
open TerminalModelNumerals (Generated)
open RHEndpointUnit (cutoff)
open SpreadGreedyScalar (translates)
open PrimeRemainderCofinalPlaces (cutoffWithPlaces)
open PrimeRemainderPairedSourceConfiguration (Inputs)
open PrimeRemainderCenterName (source)
open TerminalPrimeRecurrence (checks local_of_checks)
open GammaEulerMesh (factorial_positive)

variable {Γ : List (Fm PTm 1)}

variable {M : PRAModel} {x : M.V}

theorem valid_source (s : PrimeRemainderPairedSourceConfiguration.Inputs) (t B P : PTm 1)
    (left : s.leftModulus = num 18480)
    (src : Γ ⊢[PRAAx] source s.leftModulus s.twist ⋏ source s.rightModulus s.twist)
    (large : Γ ⊢[PRAAx] le (cutoffWithPlaces s t) cutoffCoordinate)
    (hB : Γ ⊢[PRAAx] le one B) :
    Γ ⊢[PRAAx] valid (data s cutoffCoordinate t B P) (var 0) := by
  have three : Γ ⊢[PRAAx] le (num 3) s.leftModulus := by rw [left]; ipra_le!
  have four : Γ ⊢[PRAAx] dvd (two*two) s.leftModulus := by
    rw [left]
    exact dvd_of_eq' (w := num 4620) (Common.pos_of_one_le (by ipra_pos)) (by ipra_ring)
  have six : Γ ⊢[PRAAx] dvd (num 6) s.leftModulus := by
    rw [left]
    exact dvd_of_eq' (w := num 3080) (Common.succ_pos (num 5)) (by ipra_ring)
  have guards := cofinal_ready s cutoffCoordinate t B P src.andE₁ src.andE₂ large hB three four six
  unfold ready at guards
  ipra_rcases guards as ⟨_,_,_,hq,_,hx,hfar,hb,div,_⟩
  simp only [valid,at_variable]
  exact .andI (le_trans Common.one_le_two hq)
    (.andI hx (.andI hfar (.andI hb (.andI div (factorial_positive _)))))

theorem dominates.valid_source (dom : dominates M x) (y B P : PTm 1)
    (hB : le one B ∈ theory M x) :
    let r := (ordinary y).actual RHEndpointUnit.cutoff y
    let s := r.movingInputs
    let t := movingOrder r.tailOrder
    valid (data s cutoffCoordinate t B P) (var 0) ∈ theory M x := by
  intro r s t
  have use := prepend hB (prepend (dom.ordinary_supply y) (by simp [Uses] : Uses (theory M x) []))
  exact close (maximal M x) use (OrdinaryInvolutionBounded.valid_source s t B P (query_modulus r)
    (r.supply_sources r.tailOrder).wk (item use 1).andE₁.andE₂ (item use 0))

theorem dominates.probes (dom : dominates M x) (gen : Generated M x) (y F : PTm 1) :
    let r := (ordinary y).actual RHEndpointUnit.cutoff y
    let s := r.movingInputs
    let t := movingOrder r.tailOrder
    ∀ p : OrbitSample s t, le one p.M ∈ theory M x → fieldInput p.data p.L p.r ∈ theory M x →
      let o := data s cutoffCoordinate t p.M (fieldPrime s t)
      let τ := translates s cutoffCoordinate t p.M p.a.columns p.m
      checks o F τ (two*p.m) p.m p.r p.data p.L (theory M x) →
      localCheck p.data p.L p.r o F τ (two*p.m) p.m (row o F one) (row o F p.a.columns) p.u
        ∈ theory M x := by
  intro r s t p hM field o τ hs
  exact local_of_checks o F τ (two*p.m) p.m p.r p.data p.L p.u gen
    (dom.valid_source y p.M (fieldPrime s t) hM) field.1 hs

#print axioms valid_source
#print axioms dominates.valid_source
#print axioms dominates.probes

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.OrdinaryInvolutionBounded
