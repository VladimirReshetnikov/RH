import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullPrefix
import IPRADerivations.AnalyticNumberTheory.GRH.HeckeColength.Residue.HeckeColengthResidueIdentityDeterminant

/-! The identity starts with unit determinant, and the clearing operation preserves that exact determinant coordinate by coordinate. -/

set_option autoImplicit false
set_option maxHeartbeats 1330000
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

def unit (P : PTm n) := unitVector P
ipra_subst unit [residueWordVector,subst_digitRows,modulus,width,unitWord]

def agrees (d X U : PTm n) :=
  Fm.all (lt (var 0) (Syn.shift d) ⟶
    entry (Syn.shift X) (var 0) ≐ entry (Syn.shift U) (var 0))
ipra_subst agrees [Syn.subst_shift,Syn.shift_subst]

def unimodular (P C g h : PTm n) := agrees (width P) (det P C (unit P) g h) (unit P)
ipra_subst unimodular [subst_agrees,subst_det,subst_unit,width]

theorem unit_at (P C g h l : PTm n) (u : Γ ⊢[PRAAx] unimodular P C g h)
    (hl : Γ ⊢[PRAAx] lt l (width P)) :
    Γ ⊢[PRAAx] entry (det P C (unit P) g h) l ≐ entry (unit P) l := by
  ipra_elim u at l with [hl] using [unimodular,agrees,subst_entry]

theorem unit_start (p D S h : PTm n) (hp : Γ ⊢[PRAAx] prime p) (hD : Γ ⊢[PRAAx] le one D) :
    let P := packet p D S
    Γ ⊢[PRAAx] unimodular P (tensor p D) (residueIdentity P h) h := by
  dsimp only
  unfold unimodular agrees
  ipra_enter [hl] with [hp,hD] using [Fermat.subst_prime,subst_entry,subst_det,subst_unit,
    subst_packet,subst_tensor,subst_residueIdentity,width]
  ipra_scope l sh Δ shifting [p,D,S,h]
  exact monic_residue_identity_det_at _ D' (polynomial p' D') S' h' l (big hp) hD (fits D' hp) hl

theorem unit_clear (p D S g A h m k r : PTm n) (hp : Γ ⊢[PRAAx] prime p)
    (hD : Γ ⊢[PRAAx] le one D) (hr : Γ ⊢[PRAAx] lt r h) :
    let P := packet p D S
    let C := tensor p D
    (Γ ⊢[PRAAx] unimodular P C g h) →
    (Γ ⊢[PRAAx] unimodular P C (clear P C g A h m k r) h) := by
  dsimp only
  intro u
  unfold unimodular agrees
  ipra_enter [hl] with [hp,hD,hr,u] using [Fermat.subst_prime,subst_entry,subst_det,subst_unit,
    subst_packet,subst_tensor,subst_clear,subst_unimodular,width]
  ipra_scope l sh Δ shifting [p,D,S,g,A,h,m,k,r]
  let P := packet p' D' S'
  let C := tensor p' D'
  exact (shear_det _ D' (polynomial p' D') S' (unit P) (form P C g' A' h' m' k') r' g' h' l
    (big hp) hD (fits D' hp) hr hl).eqTrans (unit_at P C g' h' l u hl)

#print axioms unit_at
#print axioms unit_start
#print axioms unit_clear

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame
