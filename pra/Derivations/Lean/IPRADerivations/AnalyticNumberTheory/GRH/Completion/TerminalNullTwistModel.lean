import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullTwistCancel
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullJetDetection

/-! After a nonzero twist the surviving coordinate may move. In a
generated model it still has a term name and its stored residue
is nonzero at the original precision. -/

set_option autoImplicit false
set_option maxHeartbeats 1500000
set_option maxRecDepth 7200

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame

open_ipra
open LeanProofs.ConciseIPRA
open LeanProofs.IPRA.Foundations.MasterCertificate (entry)
open LeanProofs.IPRA.Foundations.ModelCompleteness (PRAModel)
open TerminalModelGuard (theory maximal)
open TerminalModelNumerals (Generated)
open TerminalContext (Uses close)
open TerminalRateAccount (prepend item)
open HeckeColengthMonicResidueRepack (packResidueVector)
open HeckeColengthPackedMinor (width)
open Primes (prime)

variable {M : PRAModel} {x : M.V}
variable (g : Generated M x) (p F S H X Y i : PTm 1)
    (hp : prime p ∈ theory M x) (hF : le one F ∈ theory M x)
    (nz : (packResidueVector p F X ≐ zero) ∉ theory M x) (hi : lt i F ∈ theory M x)
    (live : (rem (entry Y i) (pw p (succ H)) ≐ zero) ∉ theory M x)

include g hp hF nz hi live

theorem twist_witness :
    ∃ l : PTm 1, lt l F ∈ theory M x ∧ (entry (liftMul p F S H X Y) l ≐ zero) ∉ theory M x := by
  by_contra! none
  have hn : neg (packResidueVector p F X ≐ zero) ∈ theory M x := nz
  have use := prepend hp (prepend hF (prepend hn (prepend hi (by simp [Uses] : Uses (theory M x) []))))
  have gone := (zero_iff g (liftMul p F S H X Y) (width (liftPacket p F S H))).mpr (by
    intro l hl
    have t := prepend hl use
    exact none l (close (maximal M x) t
      (lt_congr (.eqRefl l) (lift_fields p F S H).andE₂ (item t 0))))
  have t := prepend gone use
  exact live (close (maximal M x) t (twist_cancel_at p F S H X Y i
    (item t 1) (item t 2) (item t 3) (item t 4) (item t 0)))

theorem twist_witness_mod :
    ∃ l : PTm 1, lt l F ∈ theory M x ∧
      (rem (entry (liftMul p F S H X Y) l) (pw p (succ H)) ≐ zero) ∉ theory M x := by
  obtain ⟨l,hl,hit⟩ := twist_witness g p F S H X Y i hp hF nz hi live
  refine ⟨l,hl,?_⟩
  intro bad
  have use := prepend hp (prepend hl (prepend bad (by simp [Uses] : Uses (theory M x) [])))
  exact hit (close (maximal M x) use
    ((twist_reduced p F S H X Y l (item use 0) (item use 1)).eqSymm.eqTrans (item use 2)))

#print axioms twist_witness
#print axioms twist_witness_mod

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame
