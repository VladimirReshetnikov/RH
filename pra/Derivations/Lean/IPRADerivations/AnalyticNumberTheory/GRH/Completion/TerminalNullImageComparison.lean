import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullImageLocal
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullMinorSourceAddressedImage
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullLinearJetComparison

/-! Use the computed direction table for both the modular column and the divided derivative pullback. -/

set_option autoImplicit false
set_option maxHeartbeats 2200000
set_option maxRecDepth 7000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.ImageReadout

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.ConciseIPRA
open LeanProofs.IPRA.Foundations.ModelCompleteness (PRAModel)
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry)
open TerminalModelGuard (theory maximal)
open TerminalModelInstances (all_iff)
open TerminalModelNumerals (Generated)
open TerminalContext (Uses close)
open TerminalRateAccount (prepend item)
open GaussianRationalSyntheticBounds (natCode)
open Primes (prime)
open RationalArithmetic (multiply)
open RationalAlgebra (multiply_congr)
open GaussianRationalHorner (qmul qzero)
open GaussianRationalSyntheticDivision (qmul_congr qmul_zero_right)
open MinorSource (fixed weights context family width)
open MinorAxis (factors)
open TerminalFillingTraceLabelCounts (traceHeightSum)
open TerminalJetChain (first)
open RationalFiniteFubini (column)
open MinorAxis (setup)
open MinorSource (shared sites targets)
open MinorSubst (slotImage volume)
open GaussianRationalLowCoefficientConvolution (exponentCoefficient)
open MinorSource (table addressed addressed_coherent)
open MinorSubst (sourcePullback source_comparison)
open TerminalFillingKronecker (totalDegree)
open TerminalFillingTraceLabelCounts (degreeCounts)

variable {Γ : List (Fm PTm 1)}

variable {M : PRAModel} {x : M.V} (a : FamilyNetwork 1)

def pullbacks (T Z G C m b D I P J : PTm 1) (F : PTm 2) (Ω : Set (Fm PTm 1)) : Prop :=
  let Y := table T a.records Z a.Q
  let S := sites T a.records a.Q
  let V := targets T a.records a.Q
  let r := width a.records a.Q
  let d := traceHeightSum V r r
  let U := slotCount a.Q b
  ∀ i : PTm 1, lt i (slotTerms b S V r) ∈ Ω →
    (TerminalJetDivisibility.coefficient (slotFilling b S V r) r d i ≐ qzero) ∉ Ω →
    (totalDegree (degreeCounts (succ d) i U) U ≐ d) ∈ Ω →
    a.poweredCoefficient D I Ω P (sourcePullback Y G C m a.Q b d i F J)

theorem comparison (g : Generated M x) (T Z G C m b D I P l c J : PTm 1) (F : PTm 2)
    (hp : prime a.p ∈ theory M x) (ok : a.valid (theory M x))
    (shape : setup T a.records a.Q ∈ theory M x)
    (whereAt : addressed T a.records a.Q G C m b ∈ theory M x)
    (live : ∀ v : PTm 1, lt v a.fullWords ∈ theory M x → a.fullFits v ∈ theory M x →
      weightAgreement a T Z P b l c v ∈ theory M x)
    (action : pullbacks a T Z G C m b D I P J F (theory M x)) :
    let A := inputs (family T a.records a.Q)
    let S := sites T a.records a.Q
    let V := targets T a.records a.Q
    let r := width a.records a.Q
    let d := traceHeightSum V r r
    ∃ B : PTm 3, a.ordinaryAccuracy (theory M x) P b l S V r A r B J c ∧
      a.ordinaryAction D I (theory M x) b S V r P (jetFunctional d (volume a.Q b m) F) B J := by
  intro A S V r d
  let Y := table T a.records Z a.Q
  have ctx := prepend whereAt (by simp [Uses] : Uses (theory M x) [])
  have ready := close (maximal M x) ctx (addressed_coherent T a.records Z a.Q G C m b (item ctx 0))
  exact source_comparison a P b l S V r A r J c D I F Y G C m
    (fun j _ => local_accuracy a g T Z Y G C m P b l c hp ok shape ready live j) action

#print axioms comparison

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.ImageReadout
