import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullRowSelected
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullRowLive

/-! At the precision chosen by the target entry, select a live coordinate and a live signed summand of the determinant product. Both selections are local to the generated model. -/

set_option autoImplicit false
set_option maxHeartbeats 1900000
set_option maxRecDepth 7000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.FrameData

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.ConciseIPRA
open LeanProofs.IPRA.Foundations.ModelCompleteness (PRAModel)
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry)
open LeanProofs.IPRA.Foundations.SequenceComposition (entry_congr)
open TerminalModelGuard (theory maximal)
open TerminalModelInstances (all_iff)
open TerminalModelNumerals (Generated)
open TerminalContext (Uses close)
open TerminalRateAccount (prepend item)
open HeckeColengthResidueSums (weightedVector weighted_vector_at coordinateBody coordinate_body_at)
open HeckeColengthPackedMinor (width)
open Primes (prime)
open Valuation (val)
open LeanProofs.IPRA.Foundations.GapDecision (zabs)
open TerminalJetExponential (scales)
open RationalSupMetric (numeratorOf denominatorOf)
open RationalPrimeValuation (nonzero)

variable {Γ : List (Fm PTm 1)}

variable {M : PRAModel} {x : M.V} (a : FrameData 1)
    (hp : prime a.p ∈ theory M x) (h : a.family.valid ∈ theory M x)
    (R i : PTm 1) (hi : lt i a.family.size ∈ theory M x) (hq : nonzero (entry R i) ∈ theory M x)
    (cap : a.coversLabels ∈ theory M x)

include hp h hi hq cap

theorem product_witness (g : Generated M x) (u : PTm 1) :
    ∃ l : PTm 1, lt l a.degree ∈ theory M x ∧ (entry (a.products u R i) l ≐ zero) ∉ theory M x := by
  obtain ⟨l,hl,nz⟩ := a.detecting_coordinate hp h R i hi hq g u
  have use := prepend hp (prepend h (prepend cap (prepend hl (by simp [Uses] : Uses (theory M x) []))))
  refine ⟨l,close (maximal M x) use (lt_congr (.eqRefl _) (lift_fields a.p a.degree a.S (rowOrder a.p u R i)).andE₂ (item use 3)),?_⟩
  intro bad
  have t := prepend bad use
  have eq := a.changed_products u R i (item t 1) (item t 2) (item t 3)
  exact nz (close (maximal M x) t ((entry_congr eq (.eqRefl l)).eqTrans (item t 0)))

theorem contribution_witness (g : Generated M x) (u : PTm 1) :
    ∃ l j : PTm 1, lt l a.degree ∈ theory M x ∧ lt j a.family.size ∈ theory M x ∧
      (entry (a.products u R i) l ≐ zero) ∉ theory M x ∧ (a.contribution u R i l j ≐ zero) ∉ theory M x := by
  obtain ⟨l,hl,nz⟩ := a.product_witness hp h R i hi hq cap g u
  let H := rowOrder a.p u R i
  have use := prepend hp (by simp [Uses] : Uses (theory M x) [])
  have pos := close (maximal M x) use (pw_one_le (le_trans Common.one_le_two (item use 0).andE₁) (succ H))
  obtain ⟨j,hj,live⟩ := live_contribution g changedWeight changedBody _ _ a.family.size
    (a.productData u R i) l pos hl nz
  refine ⟨l,j,hl,hj,nz,?_⟩
  intro bad
  have t := prepend h (prepend hj (prepend bad (by simp [Uses] : Uses (theory M x) [])))
  exact live (close (maximal M x) t ((a.contribution_eq u R i l j (item t 0) (item t 1)).eqTrans (item t 2)))

#print axioms product_witness
#print axioms contribution_witness

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.FrameData
