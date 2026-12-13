import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullRawOrderWeighted
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullRawOrderRows
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullBlendMomentEstimate

/-! A single polynomial comparison for each active jet suffices for the cleared derivative bound. -/

set_option autoImplicit false
set_option maxHeartbeats 2700000
set_option maxRecDepth 7000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.Blend

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.ModelCompleteness (PRAModel)
open TerminalModelGuard (theory maximal)
open TerminalModelNumerals (Generated)
open TerminalContext (Uses close)
open TerminalRateAccount (prepend item)
open Primes (prime)
open MinorSource (family width records)
open MinorAxis (setup)
open ImageReadout (inputs)
open MinorSubst (volume)
open RationalPrimeValuation (nonzero)
open LeanProofs.IPRA.Foundations.MasterCertificate (entry)
open MinorSource (sites targets)
open TerminalFillingTraceLabelCounts (traceHeightSum degreeCounts)
open TerminalFillingKronecker (totalDegree)
open GaussianRationalHorner (qzero)

variable {Γ : List (Fm PTm 1)}

variable {M : PRAModel} {x : M.V} (a : FamilyNetwork 1)

def paidRows (T G C m b J u : PTm 1) (F : PTm 2) (Ω : Set (Fm PTm 1)) : Prop :=
  let S := sites T a.records a.Q
  let V := targets T a.records a.Q
  let r := width a.records a.Q
  let d := traceHeightSum V r r
  let U := slotCount a.Q b
  ∀ i : PTm 1, lt i (slotTerms b S V r) ∈ Ω →
    (TerminalJetDivisibility.coefficient (slotFilling b S V r) r d i ≐ qzero) ∉ Ω →
    (totalDegree (degreeCounts (succ d) i U) U ≐ d) ∈ Ω →
    paidPolynomial a T u (jets T a.records G C m a.Q b d i (nodes a) F J) Ω

theorem polynomial_derivative_estimate (g : Generated M x) (hp : prime a.p ∈ theory M x)
    (D I K : PTm 1)
    (hI : le I D ∈ theory M x) (hs : TerminalJetExponential.scales a.p D I K ∈ theory M x)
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
    blocks a B G C (theory M x) →
    nonzero (entry R i) ∈ theory M x →
    paidRows a T G C m b J u F (theory M x) →
    clearedEstimate a.p a.J D I K d (slotCost a.p a.Q b d) w a.fees (entry R i) ∈ theory M x := by
  intro T A r d U R J u localData hq read
  have nz := mass_nonzero a g E B G C m b localData
  refine grid_derivative_estimate a g hp D I K hI hs perm lim b hb ok i hi fits E B G C m w F shape nz hq ?_
  intro l _ _ _ e he live deg
  refine a.integral_powered _ _ _ _ ?_ ?_
  · exact close (maximal M x) (by simp [Uses] : Uses (theory M x) [])
      (RationalFiniteSum.sum_well_formed _ _ _)
  · exact weighted_integral a g T _ b l u _ hp nz (read e he live deg)

#print axioms polynomial_derivative_estimate

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.Blend
