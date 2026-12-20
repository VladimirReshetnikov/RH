import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullVectorJetSource

/-! Projecting the weighted vector of retained minors gives the actual
input to the comparison, at the precision used by the jet estimate. -/

set_option autoImplicit false
set_option maxHeartbeats 1740000
set_option maxRecDepth 7000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.VectorJet

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.ConciseIPRA
open LeanProofs.IPRA.Foundations.ModelCompleteness (PRAModel)
open LeanProofs.IPRA.Foundations.GeneratedModels (theory of_derivation)
open Primes (prime)
open LeanProofs.IPRA.Foundations.MasterCertificate (entry)
open RationalPrimeDivisibility (agreeing_terms_in_model)
open GaussianRationalSyntheticBounds (natCode)

variable {M : PRAModel} {x : M.V} (a : FamilyNetwork 1)

theorem source_column_agrees (P b l : PTm 1)
    (A : PTm 2) (s d j : PTm 1) (hp : prime a.p ∈ theory M x)
    (hl : lt l a.degree ∈ theory M x) :
    agreesAt a.p (succ P) (a.retainedCoefficient P b l A s d j)
      (natCode (entry (sourceColumn a P b A s d j) l)) ∈ theory M x := by
  let L := a.retainedScalar P b l
  let R := readVector (samples a (succ P) b) l
  have terms := agreeing_terms_in_model (M := M) (x := x) L R a.p (succ P) a.fullWords
      (var 0) (var 0) (by
    intro v _
    unfold R
    rw [read_vector_at, slot_inst]
    exact of_derivation (ipra_uses [hp, hl])
      (agree_congr (.eqRefl _) (samples_read a P b l v Prf.hyp1) (agree_self _ _ _ Prf.hyp0)))
  exact of_derivation (ipra_uses [hp, hl, terms]) (agree_chain Prf.hyp0
    (agree_filling_column L R A s d a.p (succ P) a.fullWords j (var 0) Prf.hyp0 Prf.hyp2)
    (retained_projection a P b l A s d j Prf.hyp0 Prf.hyp1))

#print axioms source_column_agrees

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.VectorJet
