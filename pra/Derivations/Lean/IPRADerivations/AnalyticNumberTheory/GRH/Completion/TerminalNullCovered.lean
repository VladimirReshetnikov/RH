import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullSimultaneous
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullChoiceNeighbor

/-! A forced test for an edge means that one pairing evaluation vanishes opposite a singleton, or all coordinate evaluations vanish on one of its sides. -/

set_option autoImplicit false
set_option maxHeartbeats 1630000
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
open TerminalNullChoice

variable {n : ℕ} {Γ : List (Fm PTm n)}

def coordinateNull (P C g A h N i u : PTm n) :=
  Fm.all (lt (var 0) (Syn.shift h) ⟶
    nullAt (Syn.shift P) (Syn.shift C) (Syn.shift g) (Syn.shift A)
      (Syn.shift h) (Syn.shift N) (Syn.shift i) (Syn.shift u) (succ (var 0)))
ipra_subst coordinateNull [Syn.subst_shift,Syn.shift_subst]

theorem coordinate_at (P C g A h N i u j : PTm n)
    (tests : Γ ⊢[PRAAx] coordinateNull P C g A h N i u) (hj : Γ ⊢[PRAAx] lt j h) :
    Γ ⊢[PRAAx] nullAt P C g A h N i u (succ j) := by
  ipra_elim tests at j with [hj] using [coordinateNull,subst_nullAt]

theorem meet_at (P C g A h N i u X U j : PTm n)
    (tests : Γ ⊢[PRAAx] meets P C g A h N i u X U) (hj : Γ ⊢[PRAAx] lt j (succ h))
    (low : Γ ⊢[PRAAx] lt X (entry U j)) :
    Γ ⊢[PRAAx] nullAt P C g A h N i u j := by
  ipra_elim tests at j with [hj,low] using [meets,subst_nullAt,subst_entry]

theorem meet_entries (P C g A h N i u X U : PTm n)
    (tests : Γ ⊢[PRAAx] meets P C g A h N i u X U)
    (low : Γ ⊢[PRAAx] allEntries U h X) :
    Γ ⊢[PRAAx] coordinateNull P C g A h N i u := by
  unfold coordinateNull
  ipra_enter [hj] with [tests,low] using [subst_meets,subst_nullAt,subst_allEntries]
  exact meet_at _ _ _ _ _ _ _ _ _ _ _ tests (Order.succ_le_succ hj) (all_entries_at _ _ _ _ low hj)

def covered (P C g A h L i u g' A' h' L' i' u' : PTm n) :=
  (nullAt P C g' A' h' L' i' u' zero ⋏ h ≐ one) ⋎ coordinateNull P C g' A' h' L' i' u' ⋎
  (nullAt P C g A h L i u zero ⋏ h' ≐ one) ⋎ coordinateNull P C g A h L i u
ipra_subst covered [subst_nullAt,subst_coordinateNull]

theorem forced_null (P C g A h L i u g' A' h' L' i' u' X Y U V : PTm n)
    (src : Γ ⊢[PRAAx] meets P C g A h L i u X U)
    (dst : Γ ⊢[PRAAx] meets P C g' A' h' L' i' u' Y V)
    (force : Γ ⊢[PRAAx] forced U V h h' X Y) :
    Γ ⊢[PRAAx] covered P C g A h L i u g' A' h' L' i' u' := by
  unfold covered
  unfold forced at force
  ipra_rcases force as a | b | c | d with [src,dst]
  · exact .orI₁ (.andI (meet_at _ _ _ _ _ _ _ _ _ _ _ dst (Common.one_le_succ h') a.andE₁) a.andE₂)
  · exact .orI₂ (.orI₁ (meet_entries _ _ _ _ _ _ _ _ _ _ dst b))
  · exact .orI₂ (.orI₂ (.orI₁ (.andI (meet_at _ _ _ _ _ _ _ _ _ _ _ src (Common.one_le_succ h) c.andE₁) c.andE₂)))
  · exact .orI₂ (.orI₂ (.orI₂ (meet_entries _ _ _ _ _ _ _ _ _ _ src d)))

#print axioms coordinate_at
#print axioms meet_at
#print axioms meet_entries
#print axioms forced_null

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame
