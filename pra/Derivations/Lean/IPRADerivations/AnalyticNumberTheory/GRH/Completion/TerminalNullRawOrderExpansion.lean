import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullRawOrderCharge
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullRawOrderDerivative

/-! Use one polynomial over the grid for each active jet, testing only the raw grades and orders. -/

set_option autoImplicit false
set_option maxHeartbeats 1700000
set_option maxRecDepth 7000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.MinorBudget

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry sequence subst_sequence sequence_decode)
open LeanProofs.IPRA.Foundations.SequenceComposition (entry_congr)
open LeanProofs.ConciseIPRA
open LeanProofs.IPRA.Foundations.ModelCompleteness (PRAModel)
open TerminalModelGuard (theory maximal)
open TerminalModelInstances (all_iff)
open TerminalModelNumerals (Generated)
open TerminalContext (Uses close)
open TerminalRateAccount (prepend item)
open MinorSource (records)
open MinorSite (count)
open MinorAxis (setup)
open Primes (prime)
open RationalPrimeValuation (nonzero subst_nonzero subst_value)
open Blend (realNonzero subst_realNonzero)
local notation "ν" => RationalPrimeValuation.value

open RationalArithmetic (multiply)
open Blend (covers subst_covers)
open RawOrder (multiplier)
open MinorSource (family width sites targets)
open ImageReadout (inputs)
open MinorSubst (volume)
open TerminalFillingTraceLabelCounts (traceHeightSum degreeCounts)
open TerminalFillingKronecker (totalDegree)
open GaussianRationalHorner (qzero)
open Blend (size side nodes jets)

variable {Γ : List (Fm PTm 1)}

variable {M : PRAModel} {x : M.V} (a : FamilyNetwork 1)

def rawPolynomial (D I d f w : PTm 1) (Y : PTm 2) (Ω : Set (Fm PTm 1)) : Prop :=
  ∃ (R L : PTm 1) (B E : PTm 2),
    (∀ i : PTm 1, lt i (size a) ∈ Ω →
      (inst2 Y i (var 0) ≐ RationalFiniteFubini.row
        (TerminalJetChain.second B (Blend.powers a.Q (side a) R E)) i L (var 0)) ∈ Ω) ∧
    (∀ j : PTm 1, lt j L ∈ Ω → rawTerm a D I d f w (inst2 B j (var 0)) Ω)

def rawRows (T G C m b J D I f w : PTm 1) (F : PTm 2) (Ω : Set (Fm PTm 1)) : Prop :=
  let S := sites T a.records a.Q
  let V := targets T a.records a.Q
  let r := width a.records a.Q
  let d := traceHeightSum V r r
  let U := slotCount a.Q b
  ∀ i : PTm 1, lt i (slotTerms b S V r) ∈ Ω →
    (TerminalJetDivisibility.coefficient (slotFilling b S V r) r d i ≐ qzero) ∉ Ω →
    (totalDegree (degreeCounts (succ d) i U) U ≐ d) ∈ Ω →
    rawPolynomial a D I d f w (jets T a.records G C m a.Q b d i (nodes a) F J) Ω

theorem raw_rows_paid (g : Generated M x) (E V A B m b D I W w : PTm 1)
    (hp : prime a.p ∈ theory M x) (hb : le b a.N ∈ theory M x)
    (shape : setup (records a.records E V (matrices a D I A) (powers a.p W a.Q b) m a.Q b)
      a.records a.Q ∈ theory M x)
    (base : bases a A B (theory M x))
    (charge : le (fillingCharge a W V) w ∈ theory M x) (num : fitsCounts a V (theory M x))
    (K J : PTm 1) (F : PTm 2) (scale : TerminalJetExponential.scales a.p D I K ∈ theory M x) :
    let G := matrices a D I A
    let C := powers a.p W a.Q b
    let T := records a.records E V G C m a.Q b
    let d := MinorSource.degree T a.records a.Q
    rawRows a T G C m b J D I (fillingCharge a W V) w F (theory M x) →
    Blend.paidRows a T G C m b J (a.shift D I d w) F (theory M x) := by
  intro G C T d read i hi live deg
  obtain ⟨R,L,Z,U,ev,test⟩ := read i hi live deg
  refine ⟨R,L,Z,U,ev,?_⟩
  intro j hj
  exact raw_term_covers a g E V A B m b D I W w hp hb shape base charge num K d _ scale (test j hj)

#print axioms raw_rows_paid

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.MinorBudget
