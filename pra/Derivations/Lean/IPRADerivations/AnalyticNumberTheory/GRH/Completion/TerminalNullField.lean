import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullPreserve
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullZeroProduct
import IPRADerivations.Core.LogicTactics

/-! Specialize the rectangular shear to the prescribed finite field. A row with zero packed value already vanishes, and a pivot with nonzero packed value clears every other row. -/

set_option autoImplicit false
set_option maxHeartbeats 1920000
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

def polynomial (p D : PTm n) := prescribedMonicWord p (succ zero) D
def tensor (p D : PTm n) := monicProductWord (pw p (succ zero)) D (polynomial p D)
def packet (p D S : PTm n) := rawPacketFromTensor (pw p (succ zero)) D (tensor p D) S
ipra_subst polynomial [subst_prescribedMonicWord]
ipra_subst tensor [subst_monicProductWord]
ipra_subst packet [subst_rawPacketFromTensor]

def vanish (P C g A h m i j : PTm n) := zeroCoordinates (value P C g A h m i j) (width P)
ipra_subst vanish [subst_zeroCoordinates,width]

theorem big {p : PTm n} (hp : Γ ⊢[PRAAx] prime p) :
    Γ ⊢[PRAAx] le two (pw p (succ zero)) :=
  le_congr (.eqRefl _) (pw_one _).eqSymm hp.andE₁

theorem fits {p : PTm n} (D : PTm n) (hp : Γ ⊢[PRAAx] prime p) :
    Γ ⊢[PRAAx] lt (polynomial p D) (pw (pw p (succ zero)) D) :=
  lift_monic_word_lt _ _ _ _ (le_trans Common.one_le_two (big hp))

theorem positive {p : PTm n} (D S : PTm n) (hp : Γ ⊢[PRAAx] prime p) :
    Γ ⊢[PRAAx] le one (modulus (packet p D S)) :=
  raw_packet_modulus_positive _ _ _ _ (le_trans Common.one_le_two (big hp))

variable (p D S g A h m k r i j : PTm n)
  (hp : Γ ⊢[PRAAx] prime p) (hD : Γ ⊢[PRAAx] le one D)
  (hi : Γ ⊢[PRAAx] lt i h) (hk : Γ ⊢[PRAAx] lt k m)
include hp hi

theorem silent :
    let P := packet p D S
    let C := tensor p D
    (Γ ⊢[PRAAx] lt k m) →
    (Γ ⊢[PRAAx] packResidueVector p D (value P C g A h m i k) ≐ zero) →
    (Γ ⊢[PRAAx] vanish P C g A h m i k) := by
  intro P C col z
  exact zero_of_pack p D S _ hp z (product_scaled P C g A h m i k (positive D S hp) hi col)

include hD

theorem protect (hr : Γ ⊢[PRAAx] lt r h) (hj : Γ ⊢[PRAAx] lt j m) :
    let P := packet p D S
    let C := tensor p D
    (Γ ⊢[PRAAx] vanish P C g A h m i j) →
    (Γ ⊢[PRAAx] vanish P C g A h m i k ⋎ vanish P C g A h m r j) →
    (Γ ⊢[PRAAx] vanish P C (clear P C g A h m k r) A h m i j) := by
  dsimp only
  intro old safe
  unfold vanish zeroCoordinates
  ipra_enter [hl] with [hp,hD,hr,hi,hj,old,safe] using
    [Fermat.subst_prime,subst_vanish,subst_value,subst_clear,subst_packet,subst_tensor]
  ipra_scope l sh Δ shifting [p,D,S,g,A,h,m,k,r,i,j]
  exact preserve _ D' (polynomial p' D') S' g' A' h' m' k' r' i' j' l (big hp) hD (fits D' hp)
    hr hi hj old safe hl

include hk

theorem eliminate (hr : Γ ⊢[PRAAx] lt r h) (away : Γ ⊢[PRAAx] neg (i ≐ r)) :
    let P := packet p D S
    let C := tensor p D
    (Γ ⊢[PRAAx] neg (packResidueVector p D (value P C g A h m r k) ≐ zero)) →
    (Γ ⊢[PRAAx] vanish P C (clear P C g A h m k r) A h m i k) := by
  dsimp only
  intro nz
  unfold vanish zeroCoordinates
  ipra_enter [hl] with [hp,hD,hi,hk,hr,away,nz] using
    [Fermat.subst_prime,subst_packResidueVector,subst_value,subst_clear,subst_packet,subst_tensor]
  ipra_scope l sh Δ shifting [p,D,S,g,A,h,m,k,r,i]
  let P := packet p' D' S'
  let C := tensor p' D'
  have pos := positive D' S' hp
  have found := quotient_hit p' D' S' _ _ hp hD nz
    (product_scaled P C g' A' h' m' r' k' pos hr hk)
    (product_scaled P C g' A' h' m' i' k' pos hi hk)
  exact kill _ D' (polynomial p' D') S' g' A' h' m' k' r' i' l (big hp) hD (fits D' hp)
    hr hi hk away found hl

#print axioms big
#print axioms fits
#print axioms positive
#print axioms silent
#print axioms protect
#print axioms eliminate

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame
