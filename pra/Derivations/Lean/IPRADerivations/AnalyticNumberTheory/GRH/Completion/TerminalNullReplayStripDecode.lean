import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullReplayStripWord
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullReplayStripGrade

/-! Translate the encoded test back to the two slots and the coefficient in the restricted transpose. -/

set_option autoImplicit false
set_option maxHeartbeats 1600000
set_option maxRecDepth 7000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.ReplayLinear

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry sequence subst_sequence sequence_decode)
open LeanProofs.IPRA.Foundations.SequenceComposition (entry_congr)
open GaussianPolynomialDeterminantTerms (cell subst_cell)
open MinorSubst (linearIndex subst_linearIndex linear_index_lt volume subst_volume address subst_address
  slotSite slotHeight slotOrdinal slotRow slot_indices subst_slotSite subst_slotHeight subst_slotOrdinal subst_slotRow)
open GaussianRationalFiberVandermonde (table subst_table table_lookup)
open HeckeColengthResidueSums (scalarVector subst_scalarVector scalar_vector_at)
open TerminalJetResidueProducts (scaledCoordinates subst_scaledCoordinates)
open Primes (prime)
open Fermat (subst_prime)
open LiftDual (flipMatrix subst_flipMatrix)
open GaussianRationalRowIndependence (transpose_lookup)
open GradeBudget (index partner)
open SiteRead (unitInput)
open HeckeColengthPrimePrecision (rem_of_multiple_precision)
open GradeBudget (labels tariffs opposite expense item fits both_ends)
open TerminalFillingKronecker (totalDegree)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def pairLaw (p F S H m Q b e V D I R t C s r i j l : PTm n) :=
  let X := strip (pw p (succ H)) F R Q b m
  gradedEquations p V D I (pw p e * entry C i + entry C j)
    (entry (liftPairing p F S H e (X s r) (X (entry t s) r) i j m) l)
ipra_subst pairLaw [subst_gradedEquations,subst_liftPairing]

theorem read_route (p F S H m Q b e V D I R t C s r h k g j l : PTm n) :
    let w := routeWord s r h k g j l
    let u := index b (dirSite w) (dirHeight w) (dirIndex w) (dirRow w)
    let v := index b (entry t (dirSite w)) (partnerHeight w) (partnerIndex w) (dirRow w)
    let X := strip (pw p (succ H)) F R Q b m
    (Γ ⊢[PRAAx] gradedEquations p V D I (expense C (GradeBudget.atom (pw p e) u v))
      (entry (liftPairing p F S H e (X (dirSite w) (dirRow w)) (X (entry t (dirSite w)) (dirRow w))
        u v m) (dirCoordinate w))) →
    (Γ ⊢[PRAAx] pairLaw p F S H m Q b e V D I R t C s r
      (index b s h k r) (index b (entry t s) g j r) l) := by
  intro w u v X law
  ipra_rw [GradeBudget.expense_atom C (pw p e) u v] at law using [subst_gradedEquations]
  change Γ ⊢[PRAAx] pairLaw p F S H m Q b e V D I R t C (dirSite w) (dirRow w) u v (dirCoordinate w) at law
  have a := route_data (Γ := Γ) s r h k g j l
  have d := a.andE₂.andE₂
  have z := d.andE₂.andE₂
  dsimp only [u,v,w] at law
  ipra_rw [a.andE₁,a.andE₂.andE₁,d.andE₁,d.andE₂.andE₁,z.andE₁,z.andE₂.andE₁,z.andE₂.andE₂]
    at law using [subst_pairLaw,GradeBudget.subst_index,subst_entry]
  exact law

#print axioms read_route

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.ReplayLinear
