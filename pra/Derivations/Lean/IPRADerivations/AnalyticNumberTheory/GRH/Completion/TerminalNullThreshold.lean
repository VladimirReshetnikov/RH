import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullSelection

/-! A price t is paid once. Below the new threshold the current form vanishes, and every earlier threshold remains valid. -/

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

variable (p D S g A h m k W i : PTm n)
  (hp : Γ ⊢[PRAAx] prime p) (hD : Γ ⊢[PRAAx] le one D)
  (hh : Γ ⊢[PRAAx] le one h) (hi : Γ ⊢[PRAAx] lt i h) (hk : Γ ⊢[PRAAx] lt k m)
include hp hD hh hi hk

theorem current (t : PTm n) :
    let P := packet p D S
    let C := tensor p D
    let r := selected p D S g A h m k W
    (Γ ⊢[PRAAx] lt (entry (charge W h r t) i) t) →
    (Γ ⊢[PRAAx] vanish P C (clear P C g A h m k r) A h m i k) := by
  intro P C r low
  have hr := selected_lt p D S g A h m k W hh
  have away : Γ ⊢[PRAAx] neg (i ≐ r) := .impI
    (le_lt_absurd _ (charge_pays W h r t i hi.wk Prf.hyp0) low.wk)
  refine .orE (alternatives p D S g A h m k W i hp hh hi hk) ?_ ?_
  · exact protect p D S g A h m k r i k hp.wk hD.wk hi.wk hr.wk hk.wk Prf.hyp0 (.orI₁ Prf.hyp0)
  · exact eliminate p D S g A h m k r i hp.wk hD.wk hi.wk hk.wk hr.wk away.wk Prf.hyp0.andE₁

theorem earlier (j t u : PTm n) (hj : Γ ⊢[PRAAx] lt j m) :
    let P := packet p D S
    let C := tensor p D
    let r := selected p D S g A h m k W
    (Γ ⊢[PRAAx] lt (entry W i) u ⟶ vanish P C g A h m i j) →
    (Γ ⊢[PRAAx] lt (entry W r) u ⟶ vanish P C g A h m r j) →
    (Γ ⊢[PRAAx] lt (entry (charge W h r t) i) u) →
    (Γ ⊢[PRAAx] vanish P C (clear P C g A h m k r) A h m i j) := by
  intro P C r old chosen low
  have hr := selected_lt p D S g A h m k W hh
  have before := lt_of_le_of_lt (charge_grows W h r t i hi) low
  refine protect p D S g A h m k r i j hp hD hi hr hj (old.impE before)
    (.orE (alternatives p D S g A h m k W i hp hh hi hk) (.orI₁ Prf.hyp0) (.orI₂ ?_))
  exact chosen.wk.impE (lt_of_le_of_lt Prf.hyp0.andE₂ before.wk)

#print axioms current
#print axioms earlier

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame
