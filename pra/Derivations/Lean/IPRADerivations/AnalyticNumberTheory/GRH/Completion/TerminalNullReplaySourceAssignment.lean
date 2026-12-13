import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullReplaySourcePrefix
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullLinearSlotIndex

/-! Decode the same direction slots as the sparse substitution. The
assignment holds a full packed vector per slot through all products. -/

set_option autoImplicit false
set_option maxHeartbeats 470000
set_option maxRecDepth 7200

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.ReplaySource

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry)
open LeanProofs.IPRA.Foundations.SequenceComposition (entry_congr)
open GaussianPolynomialDeterminantTerms (cell subst_cell)
open Primes (prime)
open LeanProofs.IPRA.Foundations.MasterCertificate (sequence subst_sequence sequence_decode)
open MinorSubst (slotSite slotHeight slotOrdinal slot_indices subst_slotSite subst_slotHeight subst_slotOrdinal)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def value (p F S H W x N m i : PTm n) :=
  let s := slotSite N i
  let h := slotHeight N i
  dot p F S H (cell W s h) x N m s (MinorSubst.slotRow N i) (slotOrdinal N i)
ipra_subst value [MinorSubst.subst_slotRow]

def valueBody : PTm 2 :=
  let u := fstT (var 1)
  let v := sndT (var 1)
  value (fstT (fstT u)) (sndT (fstT u)) (fstT (sndT u)) (sndT (sndT u))
    (fstT (fstT v)) (sndT (fstT v)) (fstT (sndT v)) (sndT (sndT v)) (var 0)

def assignment (p F S H W x Q N m : PTm n) :=
  sequence valueBody (slotCount Q N)
    (pairT (pairT (pairT p F) (pairT S H)) (pairT (pairT W x) (pairT N m)))
ipra_subst assignment

theorem assignment_at (p F S H W x Q N m i : PTm n) (hi : Γ ⊢[PRAAx] lt i (slotCount Q N)) :
    Γ ⊢[PRAAx] entry (assignment p F S H W x Q N m) i ≐ value p F S H W x N m i := by
  refine (sequence_decode valueBody hi).eqTrans ?_
  ipra_eval [valueBody,subst_value]

theorem assignment_slot (p F S H W x Q N m s h k b : PTm n)
    (hs : Γ ⊢[PRAAx] lt s Q) (hh : Γ ⊢[PRAAx] lt h N)
    (hk : Γ ⊢[PRAAx] lt k h) (hb : Γ ⊢[PRAAx] lt b N) :
    Γ ⊢[PRAAx] entry (assignment p F S H W x Q N m) (columnSlot N s h k b) ≐
      dot p F S H (cell W s h) x N m s b k := by
  refine (assignment_at _ _ _ _ _ _ _ _ _ _ (column_slot_lt _ _ _ _ _ _ hs hh hk hb)).eqTrans ?_
  have idx := slot_indices N s h k b hh hk hb
  dsimp only [value]
  ipra_rw [idx.andE₁,idx.andE₂.andE₁,idx.andE₂.andE₂.andE₁,idx.andE₂.andE₂.andE₂] using
    [subst_dot,subst_cell]

#print axioms assignment_at
#print axioms assignment_slot

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.ReplaySource
