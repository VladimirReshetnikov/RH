import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullWordProductMap
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullPowerBlockSelection
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullWordChargeTotal

/-! Carry the encoded degree and additive slot charge through a list of powered factors. -/

set_option autoImplicit false
set_option maxHeartbeats 1000000
set_option maxRecDepth 7000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.LiftSubst

open_ipra
open LeanProofs.IPRA.Foundations.PowerBlocks
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry sequence subst_sequence sequence_decode)
open LeanProofs.IPRA.Foundations.SequenceComposition (entry_congr)
open Primes (prime)
open TerminalFillingTraceLabelCounts (degreeCounts subst_degreeCounts)
open TerminalFillingKronecker (totalDegree)
open Fermat (subst_prime)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def pricedBlocks (p d N C J X B A m : PTm n) :=
  Fm.all (lt (var 0) (Syn.shift m) ⟶
    pricedList (Syn.shift d) (Syn.shift N) (Syn.shift C)
      (entry (Syn.shift X) (var 0)) (entry (Syn.shift B) (var 0)) (entry (Syn.shift A) (var 0))
      (pw (Syn.shift p) (entry (Syn.shift J) (var 0))))
ipra_subst pricedBlocks [Syn.subst_shift,Syn.shift_subst,subst_pricedList,subst_entry]

theorem priced_block_at (p d N C J X B A m i : PTm n)
    (h : Γ ⊢[PRAAx] pricedBlocks p d N C J X B A m) (hi : Γ ⊢[PRAAx] lt i m) :
    Γ ⊢[PRAAx] pricedList d N C (entry X i) (entry B i) (entry A i) (pw p (entry J i)) := by
  ipra_elim h at i with [hi] using [pricedBlocks,subst_pricedList,subst_entry]

theorem priced_blocks_total (p d N C J X B A m : PTm n)
    (h : Γ ⊢[PRAAx] pricedBlocks p d N C J X B A m)
    (room : Γ ⊢[PRAAx] le (mass p J B m) d) :
    Γ ⊢[PRAAx] pricedWord d N C (mass p J X m) (mass p J B m) (mass p J A m) := by
  refine priced_total d N C (blockMap blockGrade p J X m) (blockMap blockGrade p J B m)
    (blockMap blockGrade p J A m) m ?_ room
  unfold pricedList
  ipra_enter [hi] with [h,room] using [subst_pricedBlocks,subst_mass,subst_blockMap]
  ipra_scope i sh Δ shifting [p,d,N,C,J,X,B,A,m]
  ipra_rw [block_grade_at p' J' X' m' i hi,block_grade_at p' J' B' m' i hi,
    block_grade_at p' J' A' m' i hi] using [subst_pricedWord]
  exact priced_total _ _ _ _ _ _ _ (priced_block_at _ _ _ _ _ _ _ _ _ _ h hi)
    (le_trans (mass_at _ _ _ _ _ hi) room)

#print axioms priced_block_at
#print axioms priced_blocks_total

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.LiftSubst
