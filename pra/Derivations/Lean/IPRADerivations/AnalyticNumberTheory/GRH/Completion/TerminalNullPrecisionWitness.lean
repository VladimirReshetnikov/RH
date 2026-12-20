import IPRADerivations.Foundations.GeneratedModels.Derivations
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullPrecisionSurvival

/-! The same detected coordinate works for every lift at the chosen
precision. Its nonvanishing only needs the original number of digits. -/

set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option maxRecDepth 7000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame

open_ipra
open LeanProofs.IPRA.Foundations.GeneratedModels (theory of_derivation)
open LeanProofs.IPRA.Foundations.MaximalContexts (item)
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.MasterCertificate (entry)
open Primes (prime)
open RationalPrimeValuation (nonzero)
open LeanProofs.IPRA.Foundations.ModelCompleteness (PRAModel)
open LeanProofs.IPRA.Foundations.GapDecision (zabs)

variable {M : PRAModel} {x : M.V} (a : FamilyNetwork 1)

theorem FamilyNetwork.precision_witness
    (hp : prime a.p ∈ theory M x)
    (b : PTm 1) (hb : le b a.N ∈ theory M x) (ok : a.valid (theory M x))
    (R i : PTm 1) (hi : lt i a.words ∈ theory M x)
    (fits : tupleFits a.Q a.base a.records i ∈ theory M x) (hq : nonzero (entry R i) ∈ theory M x)
    (u v : PTm 1) :
    let H := rowOrder a.p u (clearRow R a.words) i
    let K := H + v
    ∃ l : PTm 1, lt l a.degree ∈ theory M x ∧
      ∀ (f : ZB) (y : PTm 1), a.readsProducts (theory M x) K b l f y →
        dvd (pw a.p (succ H)) (pw a.p u * zabs (a.liftedSchur R f y)) ∉ theory M x := by
  intro H K
  let T := clearRow R a.words
  have use := ipra_uses [hp, hi, hq]
  have nz := of_derivation use
    (clear_value a.p R a.words i (item use 0) (item use 1) (item use 2)).andE₁
  obtain ⟨l,hl,live⟩ := a.precision_detect hp b hb ok T i hi fits nz u v
  refine ⟨l,hl,?_⟩
  intro f y read
  have agree := a.lifted_schur_agrees hp K b R l f y read
  let Z := a.schurSum (succ K) b (a.weights (succ K) (u+v) T)
  have seen : neg (rem (entry Z l) (pw a.p (succ K)) ≐ zero) ∈ theory M x := live
  have data := ipra_uses [hp, hl, agree, seen]
  change neg (dvd (pw a.p (succ H)) (pw a.p u * zabs (a.liftedSchur R f y))) ∈ theory M x
  apply of_derivation data
  have pos := pw_one_le (le_trans Common.one_le_two (item data 0).andE₁) (succ K)
  have defect := compose_signed_difference _ _ _ _ _ pos
    (a.signed_schur_difference K b (u+v) R l (item data 0) (item data 1)) (item data 2)
  exact precision_unshift _ _ _ _ _ (item data 0) (signed_live _ _ _ _ pos defect (item data 3))

#print axioms FamilyNetwork.precision_witness

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame
