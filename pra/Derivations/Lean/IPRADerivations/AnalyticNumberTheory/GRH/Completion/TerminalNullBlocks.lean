import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullFrame
import IPRADerivations.Core.SumSplit

/-! Flatten one pairing price and h coordinate prices per incident edge. All edges at a given place and height share one row basis. -/

set_option autoImplicit false
set_option maxHeartbeats 950000
set_option maxRecDepth 7000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry sequence subst_sequence sequence_decode)
open LeanProofs.IPRA.Foundations.SequenceComposition (entry_congr)
open HeckeColengthMonicTensor (monicProductWord subst_monicProductWord)
open HeckeColengthPackedMinor (modulus width)
open HeckeColengthRawPivotUnitReading (raw_packet_modulus_positive)
open HeckeColengthResidueUnitDeterminant (rawPacketFromTensor subst_rawPacketFromTensor)
open HeckeColengthMonicResidueRepack (packResidueVector subst_packResidueVector)
open HeckeColengthMonicWordLift (prescribedMonicWord subst_prescribedMonicWord lift_monic_word_lt)
open TerminalJetResidueProducts (zeroCoordinates subst_zeroCoordinates)
open Primes (prime)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def slot (h u i : PTm n) := succ h*u+i
ipra_subst slot

theorem slot_lt (h N u i : PTm n) (hu : Γ ⊢[PRAAx] lt u N)
    (hi : Γ ⊢[PRAAx] lt i (succ h)) :
    Γ ⊢[PRAAx] lt (slot h u i) (succ h*N) :=
  le_trans (le_congr (by unfold slot; ipra_ring) (mul_succ (succ h) u).eqSymm
    (add_le_add_left (succ h*u) hi)) (mul_le_mul_left (succ h) hu)

private def readBody : PTm 2 :=
  let d := fstT (var 1)
  entry (entry (sndT (var 1)) (quo (var 0) d)) (rem (var 0) d)

def flatten (h N B : PTm n) := sequence readBody (succ h*N) (pairT (succ h) B)
ipra_subst flatten [subst_sequence]

theorem flatten_at (h N B u i : PTm n) (hu : Γ ⊢[PRAAx] lt u N)
    (hi : Γ ⊢[PRAAx] lt i (succ h)) :
    Γ ⊢[PRAAx] entry (flatten h N B) (slot h u i) ≐ entry (entry B u) i := by
  have e := Division.div_mod_add_mul (x := i) (k := u) (Γ := Γ) (.eqRefl (succ h))
  have d := Division.div_mod_of_lt (.eqRefl _) hi
  have atSlot : Γ ⊢[PRAAx] slot h u i ≐ i+succ h*u := add_comm _ _
  refine (sequence_decode readBody (slot_lt h N u i hu hi)).eqTrans ?_
  have f : Γ ⊢[PRAAx] inst2 readBody (slot h u i) (pairT (succ h) B) ≐
      entry (entry B (quo (slot h u i) (succ h))) (rem (slot h u i) (succ h)) := by
    ipra_eval [readBody]
  refine f.eqTrans (entry_congr (entry_congr (.eqRefl _) ?_) ?_)
  · exact (congrAp2 quoF atSlot (.eqRefl _)).eqTrans
      (e.andE₁.eqTrans ((congrAdd d.andE₁ (.eqRefl _)).eqTrans (zero_add u)))
  · exact (congrAp2 remF atSlot (.eqRefl _)).eqTrans (e.andE₂.eqTrans d.andE₂)

#print axioms slot_lt
#print axioms flatten_at

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame
