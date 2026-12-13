import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullBlendMomentRows

/-! Derive the cleared derivative estimate by comparing individual finite orders at the computed grid. -/

set_option autoImplicit false
set_option maxHeartbeats 2800000
set_option maxRecDepth 7000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.Blend

open_ipra
open LeanProofs.IPRA.Analysis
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

theorem order_derivative_estimate (g : Generated M x) (hp : prime a.p ∈ theory M x)
    (D I K : PTm 1) (hD : le one D ∈ theory M x)
    (hI : le I D ∈ theory M x) (hs : TerminalJetExponential.scales a.p D I K ∈ theory M x)
    (perm : a.permutation ∈ theory M x) (lim : a.limited ∈ theory M x)
    (b : PTm 1) (hb : le b a.N ∈ theory M x) (ok : a.valid (theory M x))
    (i : PTm 1) (hi : lt i a.words ∈ theory M x) (fits : tupleFits a.Q a.base a.records i ∈ theory M x)
    (E B G C m w W Y Z t L : PTm 1)
    (shape : setup (records a.records E B G C m a.Q b) a.records a.Q ∈ theory M x) :
    let F := MinorSubst.seriesCoefficients a.p D I W Y Z t L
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
    blocks a B G C (theory M x) →
    nonzero (entry R i) ∈ theory M x →
    orderTests a T G C m b D I W Y Z t L J P u (theory M x) →
    clearedEstimate a.p a.J D I K d (slotCost a.p a.Q b d) w a.fees (entry R i) ∈ theory M x := by
  intro F T A r d U R J u H P localData hq read
  have ctx := prepend shape (by simp [Uses] : Uses (theory M x) [])
  have addr := close (maximal M x) ctx (records_addressed a.records E B G C m a.Q b)
  exact network_derivative_estimate a g hp D I K hD hI hs perm lim b hb ok i hi fits
    E B G C m w F shape localData hq
    (sampled_rows a g T G C m b D I W Y Z t L J P u hp perm
      (record_layout a T G C m b shape addr) read)

#print axioms order_derivative_estimate

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.Blend
