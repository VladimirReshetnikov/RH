import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullThreshold

/-! The first k price tests, uniformly over rows and forms. Processing a new column extends the prefix by one. -/

set_option autoImplicit false
set_option maxHeartbeats 1580000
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

def test (P C g A h m W B i j : PTm n) :=
  lt (entry W i) (entry B j) ⟶ vanish P C g A h m i j
ipra_subst test [subst_entry,subst_vanish]

def row (P C g A h m W B k i : PTm n) :=
  Fm.all (lt (var 0) (Syn.shift k) ⟶
    test (Syn.shift P) (Syn.shift C) (Syn.shift g) (Syn.shift A) (Syn.shift h) (Syn.shift m)
      (Syn.shift W) (Syn.shift B) (Syn.shift i) (var 0))
ipra_subst row [Syn.subst_shift,Syn.shift_subst]

def respects (P C g A h m W B k : PTm n) :=
  Fm.all (lt (var 0) (Syn.shift h) ⟶
    row (Syn.shift P) (Syn.shift C) (Syn.shift g) (Syn.shift A) (Syn.shift h) (Syn.shift m)
      (Syn.shift W) (Syn.shift B) (Syn.shift k) (var 0))
ipra_subst respects [Syn.subst_shift,Syn.shift_subst]

theorem respects_at (P C g A h m W B k i j : PTm n)
    (old : Γ ⊢[PRAAx] respects P C g A h m W B k)
    (hi : Γ ⊢[PRAAx] lt i h) (hj : Γ ⊢[PRAAx] lt j k) :
    Γ ⊢[PRAAx] test P C g A h m W B i j := by
  have line : Γ ⊢[PRAAx] row P C g A h m W B k i := by
    ipra_elim old at i with [hi] using [respects,subst_row]
  ipra_elim line at j with [hj] using [row,subst_test]

variable (p D S g A h m W B k : PTm n) (hp : Γ ⊢[PRAAx] prime p) (hD : Γ ⊢[PRAAx] le one D)
  (hh : Γ ⊢[PRAAx] le one h) (hk : Γ ⊢[PRAAx] lt k m)
  (old : Γ ⊢[PRAAx] respects (packet p D S) (tensor p D) g A h m W B k)
include hp hD hh hk old

theorem extend_at (i j : PTm n) (hi : Γ ⊢[PRAAx] lt i h) (hj : Γ ⊢[PRAAx] lt j (succ k)) :
    let P := packet p D S
    let C := tensor p D
    let r := selected p D S g A h m k W
    Γ ⊢[PRAAx] test P C (clear P C g A h m k r) A h m (charge W h r (entry B k)) B i j := by
  intro P C r
  ipra_cases (eq_or_ne j k) as [same,away] with [hp,hD,hh,hk,old,hi,hj]
  · ipra_rw [same] using [subst_test]
    exact .impI (current p D S g A h m k W i hp.wk hD.wk hh.wk hi.wk hk.wk (entry B k) Prf.hyp0)
  · have ltj := Order.lt_of_le_of_ne (Common.le_of_lt_succ hj) away
    have hr := selected_lt p D S g A h m k W hh
    have a := respects_at P C g A h m W B k i j old hi ltj
    have b := respects_at P C g A h m W B k r j old hr ltj
    exact .impI (earlier p D S g A h m k W i hp.wk hD.wk hh.wk hi.wk hk.wk j (entry B k)
      (entry B j) (lt_of_le_of_lt (Common.le_of_lt_succ hj) hk).wk a.wk b.wk Prf.hyp0)

theorem extend :
    let P := packet p D S
    let C := tensor p D
    let r := selected p D S g A h m k W
    Γ ⊢[PRAAx] respects P C (clear P C g A h m k r) A h m (charge W h r (entry B k)) B (succ k) := by
  dsimp only
  unfold respects row
  ipra_enter [hi,hj] with [hp,hD,hh,hk,old] using [Fermat.subst_prime,subst_respects,subst_test,
    subst_clear,subst_packet,subst_tensor,subst_charge,subst_selected,subst_entry]
  exact extend_at _ _ _ _ _ _ _ _ _ _ hp hD hh hk old _ _ hi hj

#print axioms respects_at
#print axioms extend_at
#print axioms extend

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame
