import IPRADerivations.Foundations.GeneratedModels.Derivations
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullMinorMomentTransport

/-! Every natural coefficient list with a nonvanishing residue at
precision H+1 is detected at that same precision by some real moment
row. This uses the original determinant twist survival argument. -/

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
open SpreadCodedPAdicIntegrality (sDivisible sDivisible_congr)

variable {M : PRAModel} {x : M.V} (a : FamilyNetwork 1)

theorem detect_combination (H k X i : PTm 1)
    (hp : prime a.p ∈ theory M x) (hk : le k a.N ∈ theory M x)
    (ok : a.valid (theory M x)) (hi : lt i (codeCount a) ∈ theory M x)
    (live : (rem (entry X i) (pw a.p (succ H)) ≐ zero) ∉ theory M x) :
    ∃ l : PTm 1, lt l a.degree ∈ theory M x ∧
      sDivisible a.p (succ H) (response a H k l X) ∉ theory M x := by
  have hF := of_derivation (ipra_uses [hp]) (a.positive Prf.hyp0)
  have addr := of_derivation (ipra_uses [hp, hi]) (Order.mul_lt_mul_left
    (pw_one_le (le_trans Common.one_le_two Prf.hyp0.andE₁) a.J) Prf.hyp1)
  let Y := inserted a H X
  have active : (rem (entry Y (pw a.p a.J * i)) (pw a.p (succ H)) ≐ zero) ∉ theory M x := by
    intro bad
    exact live (of_derivation (ipra_uses [bad, hp, hi])
      ((inserted_at a H X i Prf.hyp1 Prf.hyp2).eqSymm.eqTrans Prf.hyp0))
  obtain ⟨l,hl,hit⟩ := a.common_factor_witness H k Y _ hp hk
    (fun s hs => (ok s hs).2.1) addr active
  refine ⟨l,hl,?_⟩
  intro bad
  have ctx := ipra_uses [hp, hF, hl, bad, response_value a H k l X hp]
  refine hit (of_derivation ctx ?_)
  have eq := combine a.p a.degree a.S H (a.commonFactor H k) (pw a.p a.J) X (codeCount a) l
    (item ctx 0) (item ctx 1) (item ctx 2)
  have hd := sDivisible_congr a.p (succ H) (item ctx 4) (item ctx 3)
  exact (twist_reduced a.p a.degree a.S H (a.commonFactor H k) Y l (item ctx 0) (item ctx 2)).eqTrans
    (eq.eqTrans (dvd_congr (numerator_nat _) hd.andE₂))

#print axioms detect_combination

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.MinorMoment
