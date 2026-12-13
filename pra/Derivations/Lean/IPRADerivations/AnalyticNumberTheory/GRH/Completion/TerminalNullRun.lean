import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullUnimodular

/-! A primitive recursive pass over the columns. Its state pairs the current frame with the current row prices. -/

set_option autoImplicit false
set_option maxHeartbeats 1420000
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
open HeckeColengthPackedMinor (unitWord)
open HeckeColengthPivotMatrix (unitVector)
open HeckeColengthSelectedDeterminant (residueWordVector)
open TerminalRowMultiplicity (subst_digitRows)
open HeckeColengthResidueMatrixIdentity (residueIdentity subst_residueIdentity)
open HeckeColengthResidueIdentityDeterminant (monic_residue_identity_det_at)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def blank (h : PTm n) := sequence zero h zero
ipra_subst blank

def start (p D S h : PTm n) := pairT (residueIdentity (packet p D S) h) (blank h)
ipra_subst start [subst_residueIdentity,subst_packet,subst_blank]

def update (p D S A h m B k x : PTm n) :=
  let g := fstT x
  let W := sndT x
  let r := selected p D S g A h m k W
  pairT (clear (packet p D S) (tensor p D) g A h m k r) (charge W h r (entry B k))
ipra_subst update [subst_selected,subst_clear,subst_charge,subst_packet,subst_tensor,subst_entry]

private def args (p D S A h m B : PTm n) :=
  pairT (pairT (pairT p D) (pairT S h)) (pairT (pairT A m) B)

private def init : PTm 1 :=
  let x := fstT (var 0)
  start (fstT (fstT x)) (sndT (fstT x)) (fstT (sndT x)) (sndT (sndT x))

private def step : PTm 3 :=
  let x := fstT (var 2)
  let y := sndT (var 2)
  update (fstT (fstT x)) (sndT (fstT x)) (fstT (sndT x)) (fstT (fstT y))
    (sndT (sndT x)) (sndT (fstT y)) (sndT y) (var 0) (var 1)

def run (p D S A h m B k : PTm n) := ap2 (rec2 init step) k (args p D S A h m B)
ipra_subst run [args]

theorem run_zero (p D S A h m B : PTm n) :
    Γ ⊢[PRAAx] run p D S A h m B zero ≐ start p D S h := by
  refine (rec2_zero init step (args p D S A h m B)).eqTrans ?_
  ipra_eval [init,args,subst_start]

theorem run_succ (p D S A h m B k : PTm n) :
    Γ ⊢[PRAAx] run p D S A h m B (succ k) ≐ update p D S A h m B k (run p D S A h m B k) := by
  refine (rec2_succ init step k (args p D S A h m B)).eqTrans ?_
  change Γ ⊢[PRAAx] inst3 step k (run p D S A h m B k) (args p D S A h m B) ≐ _
  ipra_eval [step,args,subst_update]

theorem blank_weight (h : PTm n) : Γ ⊢[PRAAx] weight (blank h) h ≐ zero := by
  refine sum_zero_of_bounded weightBody (blank h) h ?_
  ipra_enter [hi] using [subst_blank,weight_at]
  exact (sequence_decode (zero : PTm 2) hi).eqTrans (by ipra_eval)

#print axioms run_zero
#print axioms run_succ
#print axioms blank_weight

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame
