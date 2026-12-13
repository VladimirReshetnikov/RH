import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullBlockWeight

/-! One square basis for every incident block. Read the evaluation freely using the block index and the position within that block. -/

set_option autoImplicit false
set_option maxHeartbeats 1860000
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

def commonBasis (p D S A h N B : PTm n) := basis p D S A h (succ h*N) (flatten h N B)
def commonCosts (p D S A h N B : PTm n) := costs p D S A h (succ h*N) (flatten h N B)
ipra_subst commonBasis [subst_basis,subst_flatten]
ipra_subst commonCosts [subst_costs,subst_flatten]

def nullAt (P C g A h N i u j : PTm n) := vanish P C g A h (succ h*N) i (slot h u j)
ipra_subst nullAt [subst_vanish,subst_slot]

def meets (P C g A h N i u X U : PTm n) :=
  Fm.all (lt (var 0) (Syn.shift (succ h)) ⟶
    lt (Syn.shift X) (entry (Syn.shift U) (var 0)) ⟶
    nullAt (Syn.shift P) (Syn.shift C) (Syn.shift g) (Syn.shift A) (Syn.shift h)
      (Syn.shift N) (Syn.shift i) (Syn.shift u) (var 0))
ipra_subst meets [Syn.subst_shift,Syn.shift_subst]

theorem common_frame (p D S A h N B : PTm n)
    (hp : Γ ⊢[PRAAx] prime p) (hD : Γ ⊢[PRAAx] le one D) (hh : Γ ⊢[PRAAx] le one h) :
    Γ ⊢[PRAAx] unimodular (packet p D S) (tensor p D) (commonBasis p D S A h N B) h ⋏
      (weight (commonCosts p D S A h N B) h ≐ blockWeight h B N) := by
  have f := null_frame p D S A h (succ h*N) (flatten h N B) hp hD hh
  exact .andI f.andE₁ (f.andE₂.andE₁.eqTrans (flatten_weight h N B))

theorem common_meets (p D S A h N B i u U : PTm n)
    (hp : Γ ⊢[PRAAx] prime p) (hD : Γ ⊢[PRAAx] le one D) (hh : Γ ⊢[PRAAx] le one h)
    (hi : Γ ⊢[PRAAx] lt i h) (hu : Γ ⊢[PRAAx] lt u N) (read : Γ ⊢[PRAAx] entry B u ≐ U) :
    Γ ⊢[PRAAx] meets (packet p D S) (tensor p D) (commonBasis p D S A h N B) A h N i u
      (entry (commonCosts p D S A h N B) i) U := by
  unfold meets
  ipra_enter [hj,low] with [hp,hD,hh,hi,hu,read] using [Fermat.subst_prime,subst_nullAt,
    subst_packet,subst_tensor,subst_commonBasis,subst_commonCosts,subst_entry]
  ipra_scope j sh Δ shifting [p,D,S,A,h,N,B,i,u]
  have e := (flatten_at h' N' B' u' j hu hj).eqTrans (entry_congr read (.eqRefl _))
  exact below_price p' D' S' A' h' _ (flatten h' N' B') i' (slot h' u' j) hp hD hh hi
    (slot_lt h' N' u' j hu hj) (lt_congr (.eqRefl _) e.eqSymm low)

#print axioms common_frame
#print axioms common_meets

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame
