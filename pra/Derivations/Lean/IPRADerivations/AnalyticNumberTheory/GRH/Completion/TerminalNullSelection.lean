import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullField
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullWeights

/-! A row already has zero evaluation, or the selected pivot is live and has no greater weight. The disjunction avoids any hypothesis that the form is independent of its predecessors. -/

set_option autoImplicit false
set_option maxHeartbeats 1120000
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

def selected (p D S g A h m k W : PTm n) :=
  pivot p D W (form (packet p D S) (tensor p D) g A h m k) h
ipra_subst selected [subst_pivot,subst_form,subst_packet,subst_tensor]

theorem selected_lt (p D S g A h m k W : PTm n) (hh : Γ ⊢[PRAAx] le one h) :
    Γ ⊢[PRAAx] lt (selected p D S g A h m k W) h := pivot_lt _ _ _ _ _ hh

private theorem read_pack (p D P C g A h m k i : PTm n) (hi : Γ ⊢[PRAAx] lt i h) :
    Γ ⊢[PRAAx] packResidueVector p D (entry (form P C g A h m k) i) ≐
      packResidueVector p D (value P C g A h m i k) := by
  ipra_congr (packResidueVector (var 0) (var 1) (var 2) : PTm 3)
    with [.eqRefl p,.eqRefl D,form_at P C g A h m k i hi] using [subst_packResidueVector]

theorem alternatives (p D S g A h m k W i : PTm n)
    (hp : Γ ⊢[PRAAx] prime p) (hh : Γ ⊢[PRAAx] le one h)
    (hi : Γ ⊢[PRAAx] lt i h) (hk : Γ ⊢[PRAAx] lt k m) :
    let P := packet p D S
    let C := tensor p D
    let r := selected p D S g A h m k W
    Γ ⊢[PRAAx] vanish P C g A h m i k ⋎
      (neg (packResidueVector p D (value P C g A h m r k) ≐ zero) ⋏ le (entry W r) (entry W i)) := by
  intro P C r
  let Z := form P C g A h m k
  have hr := pivot_lt p D W Z h hh
  have er := read_pack p D P C g A h m k r hr
  have ei := read_pack p D P C g A h m k i hi
  ipra_cases (eq_or_ne (packResidueVector p D (entry Z i)) zero) as [z,nz] with [hp,hh,hi,hk,er,ei]
  · exact .orI₁ (silent p D S g A h m k i hp hi hk (ei.eqSymm.eqTrans z))
  · have best := cheapest p D W Z h i hh hi nz
    exact .orI₂ (.andI (.impI (best.andE₁.wk.impE (er.wk.eqTrans Prf.hyp0))) best.andE₂)

#print axioms selected_lt
#print axioms alternatives

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame
