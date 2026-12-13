import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullCovered

/-! Apply both incident blocks to the same edge. One side can be chosen as the partner of several places without changing its frame between edges. -/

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
open TerminalNullChoice

variable {n : ℕ} {Γ : List (Fm PTm n)}

def sourceBlock (p J e M M' K K' N h : PTm n) :=
  let q := pw p e
  sourcePrices (pw p (monus J e)) (oneAtSource q M M' K K' N) (lowAtSource q K K' N) M h

def partnerBlock (p J e M M' K K' N h' : PTm n) :=
  let q := pw p e
  partnerPrices (pw p J) (oneAtSource q M M' K K' N) (lowAtSource q K K' N) M' h'

ipra_subst sourceBlock [subst_sourcePrices,subst_oneAtSource,subst_lowAtSource]
ipra_subst partnerBlock [subst_partnerPrices,subst_oneAtSource,subst_lowAtSource]

def paid (p J e M M' I R h h' X Y : PTm n) :=
  le (pw p J) (pw p e * (X + R * neighborCharge M M' I h) + (Y + R * neighborCharge M' M I h'))
ipra_subst paid [subst_neighborCharge]

theorem paid_or_null (p J e M M' K K' N I R P C g A h L i u g' A' h' L' i' u' X Y : PTm n)
    (hp : Γ ⊢[PRAAx] le one p) (he : Γ ⊢[PRAAx] le e J) (hr : Γ ⊢[PRAAx] le (pw p J) R)
    (src : Γ ⊢[PRAAx] meets P C g A h L i u X (sourceBlock p J e M M' K K' N h))
    (dst : Γ ⊢[PRAAx] meets P C g' A' h' L' i' u' Y (partnerBlock p J e M M' K K' N h')) :
    Γ ⊢[PRAAx] paid p J e M M' I R h h' X Y ⋎ covered P C g A h L i u g' A' h' L' i' u' := by
  refine .orE (neighbor_or_forced p J e M M' K K' N h h' X Y I R hp he hr) (.orI₁ Prf.hyp0) (.orI₂ ?_)
  exact forced_null P C g A h L i u g' A' h' L' i' u' X Y _ _ src.wk dst.wk Prf.hyp0

/-- Both matrices and their costs are computed from all incident edges. Only the price records at the two addresses of this edge are inspected. -/
theorem common_edge (p D S J e M M' K K' N I R A h L B i u A' h' L' B' i' u' : PTm n)
    (hp : Γ ⊢[PRAAx] prime p) (hD : Γ ⊢[PRAAx] le one D) (he : Γ ⊢[PRAAx] le e J)
    (hr : Γ ⊢[PRAAx] le (pw p J) R)
    (hh : Γ ⊢[PRAAx] le one h) (hi : Γ ⊢[PRAAx] lt i h) (hu : Γ ⊢[PRAAx] lt u L)
    (hh' : Γ ⊢[PRAAx] le one h') (hi' : Γ ⊢[PRAAx] lt i' h') (hu' : Γ ⊢[PRAAx] lt u' L')
    (src : Γ ⊢[PRAAx] entry B u ≐ sourceBlock p J e M M' K K' N h)
    (dst : Γ ⊢[PRAAx] entry B' u' ≐ partnerBlock p J e M M' K K' N h') :
    let g := commonBasis p D S A h L B
    let g' := commonBasis p D S A' h' L' B'
    let X := entry (commonCosts p D S A h L B) i
    let Y := entry (commonCosts p D S A' h' L' B') i'
    Γ ⊢[PRAAx] paid p J e M M' I R h h' X Y ⋎
      covered (packet p D S) (tensor p D) g A h L i u g' A' h' L' i' u' := by
  intro g g' X Y
  exact paid_or_null p J e M M' K K' N I R _ _ g A h L i u g' A' h' L' i' u' X Y
    (le_trans Common.one_le_two hp.andE₁) he hr
    (common_meets _ _ _ _ _ _ _ _ _ _ hp hD hh hi hu src)
    (common_meets _ _ _ _ _ _ _ _ _ _ hp hD hh' hi' hu' dst)

#print axioms paid_or_null
#print axioms common_edge

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame
