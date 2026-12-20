import IPRADerivations.Foundations.GeneratedModels.Derivations
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullMinorMomentReflect

/-! Use the common determinant twist to keep an actual moment live
at precision p^(H+1). The rank bounds suffice for the twist factors. -/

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
open MinorLift (transform)
open TerminalFillingKronecker (labelRange)
open TerminalFillingTraceLabelCounts (degreeCounts)
open HeckeColengthResidueUnitSearch (coordinateVector)
open SpreadCodedPAdicIntegrality (sDivisible)

variable {M : PRAModel} {x : M.V} (a : FamilyNetwork 1)

theorem shifted_live (H k i : PTm 1)
    (hp : prime a.p ∈ theory M x) (hk : le k a.N ∈ theory M x)
    (hm : ∀ s : PTm 1, lt s a.Q ∈ theory M x → le (a.family s).rank a.m ∈ theory M x)
    (hi : lt i a.degree ∈ theory M x) :
    ∃ l : PTm 1, lt l a.degree ∈ theory M x ∧
      (rem (entry (liftMul a.p a.degree a.S H (a.commonFactor H k)
        (coordinateVector a.degree i)) l) (pw a.p (succ H)) ≐ zero) ∉ theory M x := by
  have live := of_derivation (ipra_uses [hp, hi]) (unit_survives a.p a.degree H i Prf.hyp0 Prf.hyp1)
  exact a.common_factor_witness H k (coordinateVector a.degree i) i hp hk hm hi live

theorem survives (H k b e : PTm 1)
    (hp : prime a.p ∈ theory M x) (hk : le k a.N ∈ theory M x)
    (hm : ∀ s : PTm 1, lt s a.Q ∈ theory M x → le (a.family s).rank a.m ∈ theory M x)
    (h : labelRange (degreeCounts b e a.Q) a.Q (pw a.p a.spacing) ∈ theory M x) :
    ∃ l : PTm 1, lt l a.degree ∈ theory M x ∧ sDivisible a.p (succ H)
      (fstT (moment (transform a H k l) a.degree a.Q (succ (MinorLift.horizon a)) b e)) ∉ theory M x := by
  have base := ipra_uses [hp, h]
  have hi := of_derivation base (band_limit a.p a.J a.spacing (degreeCounts b e a.Q) a.Q
    (le_trans Common.one_le_two (item base 0).andE₁) (item base 1))
  obtain ⟨l,hl,live⟩ := shifted_live a H k _ hp hk hm hi
  refine ⟨l,hl,?_⟩
  intro bad
  have ctx := ipra_uses [bad, hp, h]
  exact live (of_derivation ctx (reflect _ _ _ _
    (network_value a H k l b e (item ctx 1) (item ctx 2)) (item ctx 0)))

#print axioms shifted_live
#print axioms survives

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.MinorMoment
