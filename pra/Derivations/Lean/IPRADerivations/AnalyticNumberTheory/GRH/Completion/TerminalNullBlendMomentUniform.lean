import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullBlendMomentCells
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullBlendMomentSpot
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullBlendMomentRows
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullLinearHomogeneousParts

/-! One identity per order and sample covers all supported slot exponents. Only the raw linear cell tests still vary with the exponent. -/

set_option autoImplicit false
set_option maxHeartbeats 2600000
set_option maxRecDepth 7000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.Blend

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.ModelCompleteness (PRAModel)
open TerminalModelGuard (theory maximal)
open TerminalModelNumerals (Generated)
open TerminalContext (Uses close)
open TerminalRateAccount (prepend item)
open TerminalFillingKronecker (labelRange)
open Primes (prime)
open MinorSource (table sites targets width)
open TerminalFillingTraceLabelCounts (traceHeightSum)
open GaussianRationalHorner (qzero)

variable {Γ : List (Fm PTm 1)}

variable {M : PRAModel} {x : M.V} (a : FamilyNetwork 1)

def uniformTests (T G C m b D I W A B r H J P u : PTm 1) (Ω : Set (Fm PTm 1)) : Prop :=
  let S := sites T a.records a.Q
  let U := targets T a.records a.Q
  let n := width a.records a.Q
  let d := traceHeightSum U n n
  ∃ (V : PTm 2) (E : PTm 1) (X : PTm 2) (c F R : PTm 1) (Z : PTm 2) (t L K : PTm 1),
    labelRange F t a.r ∈ Ω ∧
    (∀ y : PTm 1, lt y (size a) ∈ Ω →
      let Y := table T a.records (inst2 (nodes a) y (var 0)) a.Q
      let v := inst2 V y (var 0)
      let z := inst2 Z y (var 0)
      let x := inst2 X y (var 0)
      MinorSubst.transposedParts a Y G C m b d D I W A B r H J v E x c F R z t Ω ∧
      a.networkSampleData Ω D I P v E x c F R z t E L K) ∧
    (∀ i : PTm 1, lt i (slotTerms b S U n) ∈ Ω →
      (TerminalJetDivisibility.coefficient (slotFilling b S U n) n d i ≐ qzero) ∉ Ω →
      lt i (pw (succ d) (slotCount a.Q b)) ∈ Ω →
      (MinorSubst.digitTotal (succ d) (slotCount a.Q b) i ≐ d) ∈ Ω →
      le i E ∈ Ω ∧ rawCells a T D I P u V E X c F R Z t i r H L K Ω)

theorem uniform_orders (g : Generated M x) (T G C m b D I W A B r H J P u : PTm 1)
    (hp : prime a.p ∈ theory M x) (hD : le one D ∈ theory M x)
    (perm : a.permutation ∈ theory M x)
    (tests : uniformTests a T G C m b D I W A B r H J P u (theory M x)) :
    orderTests a T G C m b D I W A B r H J P u (theory M x) := by
  obtain ⟨V,E,X,c,F,R,Z,t,L,K,hf,row,checks⟩ := tests
  intro i hi nz radix deg
  obtain ⟨bound,raw⟩ := checks i hi nz radix deg
  have data (y : PTm 1) (hy : lt y (size a) ∈ theory M x) :=
    sample_mono a D I P _ E _ c F R _ t i E L K hp bound (row y hy).2
  refine ⟨V,E,X,c,F,R,Z,t,L,K,bound,hf,?_,
    network_cells a g T D I P u V E X c F R Z t i r H L K hp hD perm hf data raw⟩
  intro y hy
  exact ⟨MinorSubst.transposed_orders_of_parts a g _ G C m b _ i D I W A B r H J _ E _ c F R _ t
    deg radix bound (row y hy).1, data y hy⟩

#print axioms uniform_orders

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.Blend
