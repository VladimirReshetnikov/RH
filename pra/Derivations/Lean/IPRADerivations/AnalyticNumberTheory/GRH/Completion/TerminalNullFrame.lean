import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullInvariant
import IPRADerivations.Foundations.BoundedInductTactic

/-! Weighted null frames over the prescribed residue field. The number of forms, the row count, the costs and the coefficients are all object-language inputs. -/

set_option autoImplicit false
set_option maxHeartbeats 2200000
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

theorem run_valid (p D S A h m B k : PTm n)
    (hp : Γ ⊢[PRAAx] prime p) (hD : Γ ⊢[PRAAx] le one D) (hh : Γ ⊢[PRAAx] le one h)
    (hk : Γ ⊢[PRAAx] le k m) :
    Γ ⊢[PRAAx] check p D S A h m B k (run p D S A h m B k) := by
  ipra_binduct_upto k using [subst_check,subst_run]
  · ipra_rw [run_zero] using [subst_check]
    exact check_start p D S A h m B hp hD
  · ipra_step [ih,hi] with [hp,hD,hh,hk] using [Fermat.subst_prime,subst_check,subst_run]
    ipra_scope i sh Δ shifting [p,D,S,A,h,m,B]
    ipra_rw [run_succ] using [subst_check]
    exact check_update p' D' S' A' h' m' B' i _ hp hD hh (lt_of_lt_of_le hi hk) ih

def basis (p D S A h m B : PTm n) := fstT (run p D S A h m B m)
def costs (p D S A h m B : PTm n) := sndT (run p D S A h m B m)
ipra_subst basis [subst_run]
ipra_subst costs [subst_run]

/-- No independence or sorting hypothesis on the forms is needed. -/
theorem null_frame (p D S A h m B : PTm n)
    (hp : Γ ⊢[PRAAx] prime p) (hD : Γ ⊢[PRAAx] le one D) (hh : Γ ⊢[PRAAx] le one h) :
    let P := packet p D S
    let C := tensor p D
    let g := basis p D S A h m B
    let W := costs p D S A h m B
    Γ ⊢[PRAAx] unimodular P C g h ⋏ ((weight W h ≐ weight B m) ⋏ respects P C g A h m W B m) :=
  run_valid p D S A h m B m hp hD hh (le_refl m)

theorem below_price (p D S A h m B i j : PTm n)
    (hp : Γ ⊢[PRAAx] prime p) (hD : Γ ⊢[PRAAx] le one D) (hh : Γ ⊢[PRAAx] le one h)
    (hi : Γ ⊢[PRAAx] lt i h) (hj : Γ ⊢[PRAAx] lt j m)
    (low : Γ ⊢[PRAAx] lt (entry (costs p D S A h m B) i) (entry B j)) :
    Γ ⊢[PRAAx] vanish (packet p D S) (tensor p D) (basis p D S A h m B) A h m i j :=
  (respects_at _ _ _ _ _ _ _ _ _ _ _ (null_frame p D S A h m B hp hD hh).andE₂.andE₂ hi hj).impE low

#print axioms run_valid
#print axioms null_frame
#print axioms below_price

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame
