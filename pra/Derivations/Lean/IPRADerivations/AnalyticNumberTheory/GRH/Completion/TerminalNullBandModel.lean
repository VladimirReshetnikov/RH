import IPRADerivations.Foundations.GeneratedModels.Derivations
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullBandInduction
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullBandReplay

/-! A simultaneous coefficient identity for an internally finite list of replayed products. Use generation to supply the local comparisons one site at a time. -/

set_option autoImplicit false
set_option maxHeartbeats 2000000
set_option maxRecDepth 7000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame

open_ipra
open LeanProofs.IPRA.Foundations.GeneratedModels (of_derivation)
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.MasterCertificate (entry)
open Primes (prime)
open LeanProofs.ConciseIPRA
open LeanProofs.IPRA.Foundations.ModelCompleteness (PRAModel)
open TerminalModelGuard (theory)
open TerminalModelInstances (all_iff)
open TerminalModelNumerals (Generated)
open TerminalRateAccount (prepend item)
open TerminalSourceFamilyTable (horizon)

variable {Γ : List (Fm PTm 1)}

variable {M : PRAModel} {x : M.V}

/-- Only the pivot list P and the list of factors T need to be supplied
simultaneously. A witness for the source family is local to a site. -/
def siteRealized (Ω : Set (Fm PTm 1)) (p F S H m J c U Y K A B E N r P T s : PTm 1) : Prop :=
  let V := replayTable p F S H m J U Y K A B E N r s
  ∃ (f : Family 1) (i j : PTm 1),
    f.valid ∈ Ω ∧ le f.rank m ∈ Ω ∧ le (horizon f.shape) N ∈ Ω ∧
    f.fitsDigit p c ∈ Ω ∧ f.siteRectangle p F J c U s ∈ Ω ∧ lt i f.size ∈ Ω ∧ lt j f.size ∈ Ω ∧
    (entry P s ≐ entry f.pivots j) ∈ Ω ∧
    (entry T s ≐ transportTerm p F S H V f.diagram f.marking f.fibres f.count f.size i) ∈ Ω

theorem replayed_product (g : Generated M x) (p F S H m J c U Y K A B E N r Q P T : PTm 1)
    (hp : prime p ∈ theory M x) (fit : le (pw p J * pw (pw p c) Q) F ∈ theory M x)
    (sites : ∀ s : PTm 1, lt s Q ∈ theory M x →
      siteRealized (theory M x) p F S H m J c U Y K A B E N r P T s) :
    lt (bandIndex p J c P Q) F ∈ theory M x ∧
    (entry (bandProduct p F S H T Q) (bandIndex p J c P Q) ≐
      rem (bandScalar p J c P T Q) (pw p (succ H))) ∈ theory M x := by
  have steps : bandSteps p F S H J c P T Q ∈ theory M x := by
    unfold bandSteps
    rw [all_iff g]
    simp only [Fm.subst_imp,subst_lt,subst_bandAdvance,Syn.subst_inst_shift,Syn.subst_var,Syn.inst_zero]
    intro s hs
    change lt s Q ∈ theory M x at hs
    obtain ⟨f,i,j,valid,hm,hN,room,rect,hi,hj,pivot,row⟩ := sites s hs
    have fields := ipra_uses [hi, hj, pivot, row]
    have size := prepend hs (prepend fit (prepend room (prepend rect fields)))
    have use := prepend hp (prepend valid (prepend hm (prepend hN size)))
    exact of_derivation use (f.replay_advance p F S H m J c U Y K A B E N r Q s
      (item use 0) (item use 1) (item use 2) (item use 3) (item use 4) (item use 5) (item use 6) (item use 7)
      P T i j (item use 8) (item use 9) (item use 10) (item use 11))
  have use := ipra_uses [hp, fit, steps]
  have pos := le_trans Common.one_le_two (item use 0).andE₁
  have room := le_congr (site_weight p J c Q).eqSymm (.eqRefl _) (item use 1)
  have hF := le_trans (pw_one_le pos (siteShift J c Q)) room
  have eq := simultaneous_product p F S H J c P T Q (item use 0) hF (item use 2)
  exact ⟨of_derivation use (lt_of_lt_of_le eq.andE₁.andE₁ room),
    of_derivation use eq.andE₂⟩

#print axioms replayed_product

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame
