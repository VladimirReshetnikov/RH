import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullBlendAccuracy
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullBlendRow

/-! Apply the ordinary estimate with one weighted matrix for both the retained test and the source jet. -/

set_option autoImplicit false
set_option maxHeartbeats 3450000
set_option maxRecDepth 7000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.Blend

open_ipra
open LeanProofs.IPRA.Analysis
open RationalArithmetic (multiply subst_multiply)
open RationalAlgebra (multiply_congr multiply_commutative)
open RationalFiniteSum (sum subst_sum)
open RationalFiniteFubini (row column subst_row subst_column)
open GaussianRationalFubini (row_entry column_entry rowBody columnBody)
open TerminalJetChain (first second first_at second_at sum_eq)
open RationalFiniteFubini (rowFirst columnFirst row_sum_at column_sum_at fubini)
open TerminalJetChain (tensor row_value column_value)
open LeanProofs.ConciseIPRA
open LeanProofs.IPRA.Foundations.ModelCompleteness (PRAModel)
open TerminalModelGuard (theory maximal)
open TerminalModelInstances (all_iff)
open TerminalModelNumerals (Generated)
open TerminalContext (Uses close)
open TerminalRateAccount (prepend item)
open MinorSource (table subst_table fixed subst_fixed context weights family width sites targets addressed)
open MinorAxis (setup)
open MonomialValue (matrixCell subst_matrixCell)
open TerminalFillingTraceLabelCounts (traceHeightSum)
open ImageReadout (inputs scales)
open MinorSubst (volume directionKernel subst_directionKernel pullbackEntry subst_pullbackEntry
  pullbackTerms pullback_terms_at sourcePullback direction_row_jet)
open TerminalFillingTraceLabelCounts (degreeCounts)
open TerminalFillingKronecker (totalDegree)
open TerminalJetDivisibility (exponents_at factorial_terms_at)
open GaussianRationalSyntheticBounds (natCode)
open MinorSource (records records_addressed)
open LeanProofs.IPRA.Foundations.GapDecision (zabs)
open RationalPrimeValuation (nonzero)
open Primes (prime)
open GaussianRationalHorner (qzero)
open ImageReadout (record_layout)
open LeanProofs.IPRA.Foundations.MasterCertificate (entry)

variable {Γ : List (Fm PTm 1)}

variable {M : PRAModel} {x : M.V} (a : FamilyNetwork 1)

def pullbacks (T G C m b D I P J L : PTm 1) (Z W F : PTm 2) (Ω : Set (Fm PTm 1)) : Prop :=
  let S := sites T a.records a.Q
  let V := targets T a.records a.Q
  let r := width a.records a.Q
  let d := traceHeightSum V r r
  let U := slotCount a.Q b
  ∀ i : PTm 1, lt i (slotTerms b S V r) ∈ Ω →
    (TerminalJetDivisibility.coefficient (slotFilling b S V r) r d i ≐ qzero) ∉ Ω →
    (totalDegree (degreeCounts (succ d) i U) U ≐ d) ∈ Ω →
    a.poweredCoefficient D I Ω P
      (sum (blendBody W (jets T a.records G C m a.Q b d i Z F J)) L (var 0))

def testAt (T G C m b D I P l c J : PTm 1) (F : PTm 2) (Ω : Set (Fm PTm 1)) : Prop :=
  ∃ (L : PTm 1) (Z W : PTm 2), liveTest a T L P b l c Z W Ω ∧
    pullbacks a T G C m b D I P J L Z W F Ω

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
  obtain ⟨L,Z,W,live,action⟩ := test l hl detected
  refine ⟨_, accuracy a g T G C m L P b l (pw a.p u) J Z W hp ok shape addr live, ?_⟩
  intro e he nz deg
  exact ⟨_, action e he nz deg, row_identity g T a.records G C m a.Q b V r e Z W F J L deg⟩

#print axioms derivative_estimate

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.Blend
