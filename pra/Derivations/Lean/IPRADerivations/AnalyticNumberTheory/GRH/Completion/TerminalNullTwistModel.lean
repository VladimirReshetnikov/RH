import IPRADerivations.Foundations.GeneratedModels.Derivations
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullTwistCancel
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullJetDetection

/-! A nonzero twist may move the surviving coordinate. Its new index still has
a term name, and the residue is nonzero at the original precision. -/

set_option autoImplicit false
set_option maxHeartbeats 1500000
set_option maxRecDepth 7200

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame

open_ipra
open LeanProofs.IPRA.Foundations.GeneratedModels (theory of_derivation)
open LeanProofs.IPRA.Foundations.MaximalContexts (item)
open LeanProofs.IPRA.Algebra.FiniteAlgebra (exists_nonzero_coordinate)
open TerminalJetResidueProducts (zeroCoordinates)
open LeanProofs.IPRA.Foundations.MasterCertificate (entry)
open LeanProofs.IPRA.Foundations.ModelCompleteness (PRAModel)
open HeckeColengthMonicResidueRepack (packResidueVector)
open HeckeColengthPackedMinor (width)
open Primes (prime)

variable {M : PRAModel} {x : M.V}
variable (p F S H X Y i : PTm 1)
    (hp : prime p ∈ theory M x) (hF : le one F ∈ theory M x)
    (nz : (packResidueVector p F X ≐ zero) ∉ theory M x) (hi : lt i F ∈ theory M x)
    (live : (rem (entry Y i) (pw p (succ H)) ≐ zero) ∉ theory M x)

include hp hF nz hi live

theorem twist_witness :
    ∃ l : PTm 1, lt l F ∈ theory M x ∧ (entry (liftMul p F S H X Y) l ≐ zero) ∉ theory M x := by
  have hn : neg (packResidueVector p F X ≐ zero) ∈ theory M x := nz
  have hit : zeroCoordinates (liftMul p F S H X Y) (width (liftPacket p F S H)) ∉ theory M x := by
    intro gone
    have use := ipra_uses [hp, hF, hn, hi, gone]
    exact live (of_derivation use (twist_cancel_at p F S H X Y i
      (item use 0) (item use 1) (item use 2) (item use 3) (item use 4)))
  obtain ⟨l,hl,ne⟩ := exists_nonzero_coordinate hit
  exact ⟨l,of_derivation (ipra_uses [hl])
    (lt_congr (.eqRefl l) (lift_fields p F S H).andE₂ Prf.hyp0),ne⟩

theorem twist_witness_mod :
    ∃ l : PTm 1, lt l F ∈ theory M x ∧
      (rem (entry (liftMul p F S H X Y) l) (pw p (succ H)) ≐ zero) ∉ theory M x := by
  obtain ⟨l,hl,hit⟩ := twist_witness p F S H X Y i hp hF nz hi live
  refine ⟨l,hl,?_⟩
  intro bad
  have use := ipra_uses [hp, hl, bad]
  exact hit (of_derivation use
    ((twist_reduced p F S H X Y l (item use 0) (item use 1)).eqSymm.eqTrans (item use 2)))

#print axioms twist_witness
#print axioms twist_witness_mod

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame
