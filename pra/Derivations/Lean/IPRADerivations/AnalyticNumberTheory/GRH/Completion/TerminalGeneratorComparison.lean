import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalGeneratorProducer
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalCorrectedComparison
import IPRADerivations.AnalyticNumberTheory.GRH.Terminal.Source.Products.TerminalGainCofinalSource

/-! Apply the trace estimates at the rank selected by the two level
actions. Use the cofinal place family for the local tests and the price,
so the only additional source condition is the exceptional prime range. -/

set_option autoImplicit false
set_option maxHeartbeats 790000
set_option maxRecDepth 7400

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalGeneratorComparison

open_ipra
open LeanProofs.IPRA.Analysis.GammaEulerMesh (factorial_positive)
open LeanProofs.IPRA.Foundations.SequenceComposition (length)
open NearRowsCofinal (cutoffCoordinate)
open PrimeRemainderAdmissibleConductor (selected_conductor)
open PrimeRemainderAdmissibleSeparation (selected_scale_separation)
open PrimeRemainderCenterName (source)
open PrimeRemainderCofinalNearScale (atNear cutoffFloor)
open PrimeRemainderCofinalPlaces (cutoffWithPlaces fixed_place_ratio radix_room totalPlaceCount)
open PrimeRemainderPairedSourceConfiguration (Inputs)
open ScalarElevenCofinal (scalarAtCutoff11)
open TerminalActionComparison (Full)
open TerminalGainCofinalSource (data)
open TerminalGeneratorCaps (Prior)
open TerminalGeneratorProducer (Local)
open TerminalGramProducer (Rates)
open TerminalJoinNearBound (base)
open TerminalLocalHeight (Budget)
open TerminalOrbitCeiling (selected target)
open TerminalOriginalPrimeExponent (SourceData)

variable {Γ : List (Fm PTm 1)}

theorem source_at (S : Inputs) (x t M P : PTm 1) (u : TerminalCorrectedProducer.Input)
    (r : PTm 1) (b : Budget) (L : PTm 1)
    (sources : Γ ⊢[PRAAx] source S.leftModulus S.twist ⋏ source S.rightModulus S.twist)
    (large : Γ ⊢[PRAAx] le (cutoffWithPlaces S t) x) (hM : Γ ⊢[PRAAx] le one M)
    (far : Γ ⊢[PRAAx] le (data S x t M P).far P) :
    Γ ⊢[PRAAx] (u.data r (data S x t M P) b L).source := by
  let s := data S x t M P
  let a := (atNear S x t).geometry.scale
  let v := length s.places
  let c := totalPlaceCount x
  have floor : Γ ⊢[PRAAx] le (cutoffFloor S t) x := le_trans (le_add_right _ _) large
  have ratio := fixed_place_ratio S x t floor (radix_room S x t large)
  have Q := selected_conductor S x t v c a sources.andE₁ sources.andE₂ floor
    ratio.andE₁ (le_refl a) ratio.andE₂
  ipra_rcases selected_scale_separation S x t v c a M sources.andE₁ sources.andE₂ floor
    ratio.andE₁ (le_refl a) ratio.andE₂ hM as ⟨hx,pow,_,hb,div,_⟩
  have hN := le_trans (le_base_pw (Common.one_le_succ (num 999999))) pow
  have hB := le_trans (Common.one_le_succ (num 4)) hb
  exact .andI (factorial_positive _) (.andI Q.andE₁ (.andI hx
    (.andI hN (.andI hB (.andI div far)))))

structure Plan where
  full : Full
  levels : Full.Levels
  logScale : PTm 1
  exceptionPrime : PTm 1
  traces : TerminalTraceGram.Data 1
  prior : Prior
  precision : PTm 1
  rates : Rates
  localData : Local
  budget : Budget
  denominator : PTm 1
  price : TerminalCorrectedHeight.Price

namespace Plan

variable (a : Plan)

def checks (r : PTm 1) (goal : ZT 1) (s : SourceData) :=
  let u := a.traces.producer r a.localData
  let y := u.data r s a.budget a.denominator
  a.traces.observations r a.rates a.prior a.precision ⋏
    le one a.localData.power ⋏ le one a.denominator ⋏ (a.traces.field r).full r ⋏
    u.affordable r a.budget a.denominator a.rates ⋏ u.localTests r s ⋏ y.payments r goal a.price

theorem checked (r : PTm 1) (goal : ZT 1) (s : SourceData)
    (hs : Γ ⊢[PRAAx] ((a.traces.producer r a.localData).data r s a.budget a.denominator).source)
    (h : Γ ⊢[PRAAx] a.checks r goal s) :
    Γ ⊢[PRAAx] ((a.traces.producer r a.localData).data r s a.budget a.denominator).checks
      r goal a.price := by
  let u := a.traces.producer r a.localData
  dsimp only [checks] at h
  ipra_rcases h as ⟨obs,hp,hL,rank,pay,places,money⟩
  have sizes := a.traces.sizes_from_traces r a.rates a.prior a.precision a.localData s
    a.budget a.denominator obs hL rank pay places
  have guards := u.guards r s a.budget a.denominator obs.andE₁ hp hL
  exact .andI guards (.andI sizes (.andI hs money))

def requirements (S : Inputs) (t : PTm 1) :=
  let B := base S cutoffCoordinate t
  let cols := (a.full.scaled B).action.stack.columns
  let r := selected S t a.logScale cols
  let b := target S t a.logScale cols zero zero zero
  let s := data S cutoffCoordinate t a.logScale a.exceptionPrime
  le one a.logScale ⋏ a.full.levelTests B a.levels ⋏ le s.far a.exceptionPrime ⋏ a.checks r b s

theorem scalar (S : Inputs) (t : PTm 1)
    (sources : Γ ⊢[PRAAx] source S.leftModulus S.twist ⋏ source S.rightModulus S.twist)
    (large : Γ ⊢[PRAAx] le (cutoffWithPlaces S t) cutoffCoordinate)
    (h : Γ ⊢[PRAAx] a.requirements S t) :
    Γ ⊢[PRAAx] le one a.logScale ⋏ scalarAtCutoff11 S t a.logScale := by
  dsimp only [requirements] at h
  ipra_rcases h as ⟨hm,levels,far,tests⟩
  let B := base S cutoffCoordinate t
  let cols := (a.full.scaled B).action.stack.columns
  let r := selected S t a.logScale cols
  let b := target S t a.logScale cols zero zero zero
  let s := data S cutoffCoordinate t a.logScale a.exceptionPrime
  let u := a.traces.producer r a.localData
  let y := u.data r s a.budget a.denominator
  have hs := source_at S _ t _ _ u r a.budget a.denominator sources large hm far
  have ok := a.checked r b s hs tests
  exact TerminalCorrectedComparison.scalar S t ⟨a.full,a.levels,y,a.price,a.logScale⟩
    sources large (.andI hm (.andI levels ok))

#print axioms checked
#print axioms scalar

end Plan
end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalGeneratorComparison
