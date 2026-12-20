import IPRADerivations.Foundations.GeneratedModels.Derivations
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullMinorMomentCleared

/-! The weighted moment column survives after multiplication by the
common mass. The only precision lost is the explicit scaling by p^u. -/

set_option autoImplicit false
set_option maxHeartbeats 2000000
set_option maxRecDepth 7200

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.MinorMoment

open_ipra
open LeanProofs.IPRA.Foundations.GeneratedModels (theory of_derivation)
open LeanProofs.IPRA.Foundations.MaximalContexts (item)
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.ModelCompleteness (PRAModel)
open SpreadCodedPAdicIntegrality (sDivisible)
open Primes (prime)
open RationalPrimeValuation (nonzero)
open TerminalFillingKronecker (labelRange)
open TerminalFillingTraceLabelCounts (degreeCounts)

variable {M : PRAModel} {x : M.V} (a : FamilyNetwork 1)

theorem column_survives (T P k u b j : PTm 1) (E : PTm 2)
    (hp : prime a.p ∈ theory M x) (hk : le k a.N ∈ theory M x)
    (ok : a.valid (theory M x)) (nz : nonzero (Blend.mass a T) ∈ theory M x)
    (h : labelRange (degreeCounts b (inst2 E j (var 0)) a.Q) a.Q (pw a.p a.spacing) ∈ theory M x) :
    ∃ l : PTm 1, lt l a.degree ∈ theory M x ∧ sDivisible a.p (u + succ (succ P))
      (clearedColumn a T P k l (pw a.p u) b j E) ∉ theory M x := by
  have base := ipra_uses [hp, h]
  have hi := of_derivation base (band_limit a.p a.J a.spacing
    (degreeCounts b (inst2 E j (var 0)) a.Q) a.Q (le_trans Common.one_le_two (item base 0).andE₁)
    (item base 1))
  obtain ⟨l,hl,live⟩ := shifted_live a (succ P) k _ hp hk (fun s hs => (ok s hs).2.1) hi
  refine ⟨l,hl,?_⟩
  intro bad
  have ctx := ipra_uses [bad, hp, h, nz]
  exact live (of_derivation ctx (scaled_reflect a.p u _ _ _ (item ctx 1)
    (cleared_value a T P k l _ b j E (item ctx 1) (item ctx 3) (item ctx 2)) (item ctx 0)))

#print axioms column_survives

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.MinorMoment
