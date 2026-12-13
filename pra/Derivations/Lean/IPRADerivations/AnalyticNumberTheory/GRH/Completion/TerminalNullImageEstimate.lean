import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullImageComparison
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullMinorSourceConstruction
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullReductionEstimate

/-! Apply the ordinary derivative estimate with the computed site records, exact column comparison and divided pullbacks. -/

set_option autoImplicit false
set_option maxHeartbeats 3400000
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
open MinorSource (records records_addressed coherent_layout)
open LeanProofs.IPRA.Foundations.GapDecision (zabs)
open RationalPrimeValuation (nonzero)

variable {Γ : List (Fm PTm 1)}

variable {M : PRAModel} {x : M.V} (a : FamilyNetwork 1)

theorem record_layout (T G C m b : PTm 1)
    (shape : setup T a.records a.Q ∈ theory M x)
    (addr : addressed T a.records a.Q G C m b ∈ theory M x) :
    slotLayout a.Q b (sites T a.records a.Q) (targets T a.records a.Q)
      (width a.records a.Q) ∈ theory M x := by
  have ctx := prepend shape (prepend addr (by simp [Uses] : Uses (theory M x) []))
  exact close (maximal M x) ctx (coherent_layout T a.records zero a.Q _ G C m b
    (item ctx 0) (addressed_coherent _ _ _ _ _ _ _ _ (item ctx 1)))

def testAt (T G C m b D I P l c J : PTm 1) (F : PTm 2) (Ω : Set (Fm PTm 1)) : Prop :=
  ∃ Z : PTm 1, (∀ v : PTm 1, lt v a.fullWords ∈ Ω → a.fullFits v ∈ Ω →
    weightAgreement a T Z P b l c v ∈ Ω) ∧ pullbacks a T Z G C m b D I P J F Ω

theorem derivative_estimate (g : Generated M x) (hp : prime a.p ∈ theory M x)
    (D I K : PTm 1) (hI : le I D ∈ theory M x) (hs : TerminalJetExponential.scales a.p D I K ∈ theory M x)
    (perm : a.permutation ∈ theory M x) (lim : a.limited ∈ theory M x)
    (b : PTm 1) (hb : le b a.N ∈ theory M x) (ok : a.valid (theory M x))
    (i : PTm 1) (hi : lt i a.words ∈ theory M x) (fits : tupleFits a.Q a.base a.records i ∈ theory M x)
    (E B G C m w : PTm 1) (F : PTm 2)
    (shape : setup (records a.records E B G C m a.Q b) a.records a.Q ∈ theory M x) :
    let T := records a.records E B G C m a.Q b
    let A := inputs (family T a.records a.Q)
    let r := width a.records a.Q
    let d := MinorSource.degree T a.records a.Q
    let U := volume a.Q b m
    let R := a.changedRow A r d U F
    let J := commonWidth A r d a.fullWords
    let u := a.shift D I d w
    let H := rowOrder a.p u (clearRow R a.words) i
    let P := H + guardDigits a.p (jetFunctional d U F) J
    nonzero (entry R i) ∈ theory M x →
    (∀ l : PTm 1, lt l a.degree ∈ theory M x →
      let t := a.liftedSchur R (a.projectedLift P b l) (var 0)
      dvd (pw a.p (succ H)) (pw a.p u * zabs t) ∉ theory M x →
        testAt a T G C m b D I P l (pw a.p u) J F (theory M x)) →
    clearedEstimate a.p a.J D I K d (slotCost a.p a.Q b d) w a.fees (entry R i) ∈ theory M x := by
  intro T A r d U R J u H P hq test
  let S := sites T a.records a.Q
  let V := targets T a.records a.Q
  have ctx := prepend shape (by simp [Uses] : Uses (theory M x) [])
  have addr := close (maximal M x) ctx (records_addressed a.records E B G C m a.Q b)
  refine a.ordinary_derivative_estimate g hp D I K hI hs perm lim b hb ok i hi fits
    S V r w A r U F hq (record_layout a T G C m b shape addr) ?_
  intro _ _ _ _ _ _ _ l hl _ detected
  obtain ⟨Z,live,action⟩ := test l hl detected
  exact comparison a g T Z G C m b D I P l (pw a.p u) J F hp ok shape addr live action

#print axioms record_layout
#print axioms derivative_estimate

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.ImageReadout
