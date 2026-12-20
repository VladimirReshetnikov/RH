import IPRADerivations.Foundations.GeneratedModels.Derivations
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullExtraShifted
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullScaleSchur

/-! Compute every Schur factor in precision H+2. The unscaled output
has a coordinate which is already nonzero modulo p^(H+1), using
only one evaluation of the frame program at the higher precision. -/

set_option autoImplicit false
set_option maxHeartbeats 1780000
set_option maxRecDepth 7000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.FamilyNetwork

open_ipra
open LeanProofs.IPRA.Foundations.GeneratedModels (of_derivation)
open LeanProofs.IPRA.Analysis
open LeanProofs.ConciseIPRA
open LeanProofs.IPRA.Foundations.ModelCompleteness (PRAModel)
open LeanProofs.IPRA.Foundations.MasterCertificate (entry)
open TerminalModelGuard (theory)
open TerminalModelNumerals (Generated)
open TerminalRateAccount (item)
open Primes (prime)
open RationalPrimeValuation (nonzero)

variable {Γ : List (Fm PTm 1)}

variable {M : PRAModel} {x : M.V} (a : FamilyNetwork 1)
    (g : Generated M x) (hp : prime a.p ∈ theory M x)
variable (b : PTm 1) (hb : le b a.N ∈ theory M x) (ok : a.valid (theory M x))
    (R i : PTm 1) (hi : lt i a.words ∈ theory M x)
    (fits : tupleFits a.Q a.base a.records i ∈ theory M x) (hq : nonzero (entry R i) ∈ theory M x)
include hb ok hi fits hq
include g hp

theorem extra_detect (u : PTm 1) :
    let H := rowOrder a.p u R i
    let Z := a.schurSum (succ H) b (a.weights (succ H) u R)
    ∃ l : PTm 1, lt l a.degree ∈ theory M x ∧
      (rem (entry Z l) (pw a.p (succ H)) ≐ zero) ∉ theory M x := by
  intro H Z
  obtain ⟨l,hl,live⟩ := a.shifted_detect g hp b hb ok R i hi fits hq u
  refine ⟨l,hl,?_⟩
  have nz : neg (rem (entry (a.schurSum (succ H) b (a.weights (succ H) (succ u) R)) l)
      (pw a.p (succ (succ H))) ≐ zero) ∈ theory M x := live
  have ctx := ipra_uses [hp, hl, nz]
  exact of_derivation ctx (unshift_live _ _ _ _ (item ctx 0)
    (a.schur_scale (succ H) b u R l (item ctx 0) (item ctx 1)) (item ctx 2))

#print axioms extra_detect

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.FamilyNetwork
