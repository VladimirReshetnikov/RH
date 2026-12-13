import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullRawOrderExpansion

/-! Compute the matrices in the cleared derivative estimate from integral inverse pairs and row charges. -/

set_option autoImplicit false
set_option maxHeartbeats 2400000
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

theorem frame_derivative_estimate (g : Generated M x) (hp : prime a.p ∈ theory M x)
    (D I K : PTm 1)
    (hI : le I D ∈ theory M x) (hs : TerminalJetExponential.scales a.p D I K ∈ theory M x)
    (perm : a.permutation ∈ theory M x) (lim : a.limited ∈ theory M x)
    (b : PTm 1) (hb : le b a.N ∈ theory M x) (ok : a.valid (theory M x))
    (i : PTm 1) (hi : lt i a.words ∈ theory M x) (fits : tupleFits a.Q a.base a.records i ∈ theory M x)
    (E V Z B W m w : PTm 1) (F : PTm 2)
    (shape : setup (records a.records E V (matrices a D I Z) (powers a.p W a.Q b) m a.Q b)
      a.records a.Q ∈ theory M x)
    (base : bases a Z B (theory M x))
    (charge : le (fillingCharge a W V) w ∈ theory M x) (num : fitsCounts a V (theory M x)) :
    let G := matrices a D I Z
    let C := powers a.p W a.Q b
    let T := records a.records E V G C m a.Q b
    let A := inputs (family T a.records a.Q)
    let r := width a.records a.Q
    let d := MinorSource.degree T a.records a.Q
    let U := volume a.Q b m
    let R := a.changedRow A r d U F
    let J := commonWidth A r d a.fullWords
    nonzero (entry R i) ∈ theory M x →
    rawRows a T G C m b J D I (fillingCharge a W V) w F (theory M x) →
    clearedEstimate a.p a.J D I K d (slotCost a.p a.Q b d) w a.fees (entry R i) ∈ theory M x := by
  intro G C T A r d U R J hq read
  have ord := frame_orders a E V Z B C m b D I hp hb shape base
  have data := power_costs a E V G m b (fees a D I) W hp shape ord
  exact Blend.polynomial_derivative_estimate a g hp D I K hI hs perm lim b hb ok i hi fits
    E V G C m w F shape (blocks_of_costs a V G C (fees a D I) W data) hq
    (raw_rows_paid a g E V Z B m b D I W w hp hb shape base charge num K J F hs read)

#print axioms frame_derivative_estimate

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.MinorBudget
