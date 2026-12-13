import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullSignedLiftedEstimate

/-! Evaluate the Schur sample at an arbitrary number of extra digits.
Shifting the detecting weight by the same exponent keeps it visible. -/

set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option maxRecDepth 7000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.MasterCertificate (entry)
open LeanProofs.IPRA.Foundations.SequenceComposition (entry_congr)
open Primes (prime)
open RationalPrimeValuation (nonzero)
open RationalSupMetric (numeratorOf denominatorOf rowDenominator)
open LeanProofs.ConciseIPRA
open LeanProofs.IPRA.Foundations.ModelCompleteness (PRAModel)
open TerminalModelGuard (theory maximal)
open TerminalContext (Uses close)
open TerminalRateAccount (prepend item)
open LeanProofs.IPRA.Foundations.GapDecision (zabs)
open TerminalModelNumerals (Generated)

variable {n : ℕ} {Γ : List (Fm PTm n)}

theorem row_order_add (p u v R i : PTm n)
    (hp : Γ ⊢[PRAAx] prime p) (hq : Γ ⊢[PRAAx] nonzero (entry R i)) :
    Γ ⊢[PRAAx] rowOrder p (u+v) R i ≐ rowOrder p u R i + v := by
  let X := zabs (numeratorOf (entry R i))
  refine (val_p_factor p X (u+v) hp hq).eqTrans (Prf.eqTrans ?_
    (congrAdd (val_p_factor p X u hp hq) (.eqRefl v)).eqSymm)
  ipra_ring

theorem FamilyNetwork.precision_detect {M : PRAModel} {x : M.V} (a : FamilyNetwork 1)
    (g : Generated M x) (hp : prime a.p ∈ theory M x)
    (b : PTm 1) (hb : le b a.N ∈ theory M x) (ok : a.valid (theory M x))
    (R i : PTm 1) (hi : lt i a.words ∈ theory M x)
    (fits : tupleFits a.Q a.base a.records i ∈ theory M x) (hq : nonzero (entry R i) ∈ theory M x)
    (u v : PTm 1) :
    let K := rowOrder a.p u R i + v
    let Z := a.schurSum (succ K) b (a.weights (succ K) (u+v) R)
    ∃ l : PTm 1, lt l a.degree ∈ theory M x ∧
      (rem (entry Z l) (pw a.p (succ K)) ≐ zero) ∉ theory M x := by
  intro K Z
  obtain ⟨l,hl,live⟩ := a.extra_detect g hp b hb ok R i hi fits hq (u+v)
  refine ⟨l,hl,?_⟩
  intro vanish
  have use := prepend hp (prepend hq (prepend vanish (by simp [Uses] : Uses (theory M x) [])))
  apply live
  apply close (maximal M x) use
  have e := congrSucc (row_order_add a.p u v R i (item use 0) (item use 1))
  have entries := entry_congr (a.schur_precision_eq _ _ b (u+v) R e) (.eqRefl l)
  exact (congrAp2 remF entries (congrAp2 powF e (.eqRefl _))).eqTrans (item use 2)

#print axioms row_order_add
#print axioms FamilyNetwork.precision_detect

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame
