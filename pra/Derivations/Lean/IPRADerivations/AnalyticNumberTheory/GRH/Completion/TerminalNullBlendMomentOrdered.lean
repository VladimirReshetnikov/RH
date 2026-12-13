import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullBlendMomentMixed
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullBlendMomentUniform

/-! Use mixed directions once at the network horizon. Coefficient prices depend only on the exponential order. -/

set_option autoImplicit false
set_option maxHeartbeats 2700000
set_option maxRecDepth 7000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.Blend

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.ModelCompleteness (PRAModel)
open TerminalModelGuard (theory maximal)
open TerminalModelNumerals (Generated)
open TerminalFillingKronecker (labelRange)
open Primes (prime)
open MinorSource (table sites targets width)
open TerminalFillingTraceLabelCounts (traceHeightSum)
open GaussianRationalHorner (qzero)

variable {Γ : List (Fm PTm 1)}

variable {M : PRAModel} {x : M.V} (a : FamilyNetwork 1)

def mixedTests (T G C m b D I W A B r H J P u : PTm 1) (Ω : Set (Fm PTm 1)) : Prop :=
  let S := sites T a.records a.Q
  let U := targets T a.records a.Q
  let n := width a.records a.Q
  let d := traceHeightSum U n n
  ∃ (V : PTm 2) (E : PTm 1) (X : PTm 2) (c F R : PTm 1) (Z : PTm 2) (t L : PTm 1),
    labelRange F t a.r ∈ Ω ∧
    (∀ y : PTm 1, lt y (size a) ∈ Ω →
      let Y := table T a.records (inst2 (nodes a) y (var 0)) a.Q
      let v := inst2 V y (var 0)
      let z := inst2 Z y (var 0)
      let x := inst2 X y (var 0)
      MinorSubst.transposedParts a Y G C m b d D I W A B r H J v E x c F R z t Ω ∧
      a.mixedInputs Ω D I P v E x c F R z t E L) ∧
    (∀ i : PTm 1, lt i (slotTerms b S U n) ∈ Ω →
      (TerminalJetDivisibility.coefficient (slotFilling b S U n) n d i ≐ qzero) ∉ Ω →
      lt i (pw (succ d) (slotCount a.Q b)) ∈ Ω →
      (MinorSubst.digitTotal (succ d) (slotCount a.Q b) i ≐ d) ∈ Ω →
      le i E ∈ Ω ∧ a.orderedCells Ω T u D I V E X c F R Z t i r H)

theorem mixed_orders (g : Generated M x) (T G C m b D I W A B r H J P u : PTm 1)
    (hp : prime a.p ∈ theory M x) (hD : le one D ∈ theory M x)
    (perm : a.permutation ∈ theory M x)
    (tests : mixedTests a T G C m b D I W A B r H J P u (theory M x)) :
    orderTests a T G C m b D I W A B r H J P u (theory M x) := by
  obtain ⟨V,E,X,c,F,R,Z,t,L,hf,row,checks⟩ := tests
  refine uniform_orders a g T G C m b D I W A B r H J P u hp hD perm ?_
  refine ⟨V,E,X,c,F,R,Z,t,L,residualGrid a.p (a.pairingGrid P F L t E) E t,hf,?_,?_⟩
  · intro y hy
    exact ⟨(row y hy).1,a.mixed_inputs_residual D I P _ E _ c F R _ t E L (row y hy).2⟩
  intro i hi live bound degree
  obtain ⟨h,price⟩ := checks i hi live bound degree
  refine ⟨h,a.mixed_cell_polynomials g T u D I P V E X c F R Z t i r H L hp hD perm hf ?_ price⟩
  intro y hy
  exact a.mixed_inputs_mono D I P _ E _ c F R _ t i E L hp h (row y hy).2

#print axioms mixed_orders

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.Blend
