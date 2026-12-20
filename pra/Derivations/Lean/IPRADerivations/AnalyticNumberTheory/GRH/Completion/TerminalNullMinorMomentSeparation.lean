import IPRADerivations.Foundations.GeneratedModels.Derivations
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullMinorMomentKernel
import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.LargePowerRemainder

/-! Exact separation with the precision chosen from a single nonzero
coefficient. No uniform bound on all the other entries is needed. -/

set_option autoImplicit false
set_option maxHeartbeats 2000000
set_option maxRecDepth 7200

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.MinorMoment

open_ipra
open LeanProofs.IPRA.Foundations.GeneratedModels (theory of_derivation)
open LeanProofs.IPRA.Foundations.MaximalContexts (item)
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.MasterCertificate (entry)
open LeanProofs.IPRA.Foundations.ModelCompleteness (PRAModel)
open Primes (prime)
open RationalPrimeValuation (nonzero)

export LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic (visible_self)

variable {M : PRAModel} {x : M.V} (a : FamilyNetwork 1)

theorem separate (R V G C m k u X i : PTm 1)
    (hp : prime a.p ∈ theory M x) (hk : le k a.N ∈ theory M x)
    (ok : a.valid (theory M x)) (blocks : Blend.blocks a V G C (theory M x))
    (hi : lt i (codeCount a) ∈ theory M x) (live : (entry X i ≐ zero) ∉ theory M x) :
    let T := MinorSource.records a.records R V G C m a.Q k
    ∃ l : PTm 1, lt l a.degree ∈ theory M x ∧
      nonzero (weighted a T (entry X i) k l (pw a.p u) X) ∈ theory M x := by
  have survives : (rem (entry X i) (pw a.p (succ (succ (entry X i)))) ≐ zero) ∉ theory M x := by
    intro bad
    have ctx := ipra_uses [hp, bad]
    exact live (of_derivation ctx
      ((visible_self a.p (entry X i) (item ctx 0)).eqSymm.eqTrans (item ctx 1)))
  obtain ⟨l,hl,hit,_⟩ := record_detection a R V G C m (entry X i) k u X i hp hk ok blocks hi survives
  exact ⟨l,hl,hit⟩

#print axioms separate

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.MinorMoment
