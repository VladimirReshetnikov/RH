import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullVectorGridComparison

/-! Read the projected source and divided slot columns at the working precision. -/

set_option autoImplicit false
set_option maxHeartbeats 670000
set_option maxRecDepth 7000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.VectorGrid

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.ConciseIPRA
open LeanProofs.IPRA.Foundations.ModelCompleteness (PRAModel)
open LeanProofs.IPRA.Foundations.GeneratedModels (theory of_derivation)
open Primes (prime)
open LeanProofs.IPRA.Foundations.MasterCertificate (entry)
open LeanProofs.IPRA.Foundations.MaximalContexts (item)
open HeckeColengthResidueSums (scalarVector)
open GaussianRationalSyntheticBounds (natCode)
open RationalPrimeDivisibility (sDivisible_mono reverse_agreement)
open VectorJet (sourceColumn slotColumn project)
open RationalArithmetic (multiply)
open RationalFiniteFubini (column)

variable {Γ : List (Fm PTm 1)}

variable {M : PRAModel} {x : M.V} (a : FamilyNetwork 1)

def source (P b l : PTm 1) (A : PTm 2) (s d c j : PTm 1) :=
  entry (scalarVector (pw a.p (succ P)) a.degree c (sourceColumn a P b A s d j)) l

theorem projected_source (hp : prime a.p ∈ theory M x)
    (ok : a.valid (theory M x)) (P b l : PTm 1) (hl : lt l a.degree ∈ theory M x)
    (A : PTm 2) (s d c j : PTm 1) :
    agreesAt a.p (succ P)
      (multiply (natCode c) (fstT (a.projectedCoefficient P b l (fillingMatrix A s d) j)))
      (natCode (source a P b l A s d c j)) ∈ theory M x := by
  have e := a.retained_coefficient_agrees hp ok P b l hl A s d j
  have v := VectorJet.source_column_agrees a P b l A s d j hp hl
  have ctx := ipra_uses [hp, hl, e, v]
  apply of_derivation ctx
  have primeP := item ctx 0
  have back := reverse_agreement primeP (item ctx 2)
  have h := sDivisible_mono primeP (le_succ_self (succ P)) back
  have both := agree_chain primeP h (item ctx 3)
  exact VectorJet.shifted a.p (succ P) a.degree c
    (fstT (a.projectedCoefficient P b l (fillingMatrix A s d) j))
    (sourceColumn a P b A s d j) l primeP (item ctx 1) both

def target (P b l S V r : PTm 1) (B : PTm 3) (j : PTm 1) :=
  entry (slotColumn a.p (succ P) a.degree b S V r B j) l

theorem divided_target (P b l S V r : PTm 1) (B : PTm 3) (j : PTm 1)
    (hp : Γ ⊢[PRAAx] prime a.p) (hl : Γ ⊢[PRAAx] lt l a.degree) :
    Γ ⊢[PRAAx] agreesAt a.p (succ P)
      (column (TerminalJetChain.first (FamilyNetwork.slotPolynomial a.Q b S V r)
        (dividedMatrix a.Q b V r (project B l))) j (slotTerms b S V r) (var 0))
      (natCode (target a P b l S V r B j)) :=
  agree_congr (divided_column a.Q b S V r (project B l) j (slotTerms b S V r) (var 0)).eqSymm (.eqRefl _)
    (VectorJet.slot_column_agrees a.p (succ P) a.degree b S V r B j l hp hl)

#print axioms projected_source
#print axioms divided_target

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.VectorGrid
