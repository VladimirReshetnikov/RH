import IPRADerivations.Analysis.Polynomials.Products.RationalIdentityLookup
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadIndexCalibratedAddresses

/-! # Bound original packet addresses before constructing their partners

Use an identity dictionary of the size of the original nonempty
coefficient list. The selected and direct packets then need no
separate tests of their scalar addresses. The orbit data and rank
calculation are independent of this change to the trace frame. -/

set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option maxRecDepth 24000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.RuntimePermutationWords (identity subst_identity)
open LeanProofs.IPRA.Foundations.SequenceComposition (length subst_length)
open RationalAddressMap (indexPool subst_indexPool identity_address)
open RationalAddressScale (inRange address_indices subst_address)

namespace TerminalLatticeSample

variable {n : ℕ} {Γ : List (Fm PTm n)} {L k r : PTm n}

def boundedPackets (L P c k N G X r : PTm n) :=
  reflectedPackets (indexPool (length L)) (identity (length L)) P c k N G X r

ipra_subst boundedPackets [subst_reflectedPackets,subst_indexPool,subst_length,subst_identity]

theorem bounded_primary (P c N G X : PTm n) (hl : Γ ⊢[PRAAx] le one (length L))
    (hr : Γ ⊢[PRAAx] le one r) (hk : Γ ⊢[PRAAx] le r k) :
    Γ ⊢[PRAAx] primaryRange L (boundedPackets L P c k N G X r) c N G X := by
  unfold primaryRange inRange boundedPackets
  refine .andI ?_ ?_ <;>
    ipra_enter [hu] with [hl,hr,hk] using [subst_reflectedPackets,subst_indexPool,subst_identity,
      subst_address,subst_length]
  · exact identity_address hl hu (reflected_response _ _ _ _ _ hr hk (address_indices hu).andE₁)
  exact identity_address hl hu (reflected_group _ _ _ _ _ _ hr hk (address_indices hu).andE₁)

theorem bounded_auxiliary (P c N G X : PTm n) (hl : Γ ⊢[PRAAx] le one (length L))
    (hk : Γ ⊢[PRAAx] le r k) :
    Γ ⊢[PRAAx] auxiliaryRange L (boundedPackets L P c k N G X r) c N k G r := by
  dsimp only [auxiliaryRange,inRange,boundedPackets]
  refine .andI ?_ ?_ <;>
    ipra_enter [hu] with [hl,hk] using [subst_reflectedPackets,subst_indexPool,subst_identity,
      subst_address,subst_length]
  · exact identity_address hl hu
      (reflected_auxiliary _ _ _ _ _ _ hk (address_indices hu).andE₁).andE₁
  exact identity_address hl hu
    (reflected_auxiliary _ _ _ _ _ _ hk (address_indices hu).andE₁).andE₂

end TerminalLatticeSample

namespace SpreadRamifiedIndex.RegularWitness

open PrimeRemainderPairedSourceConfiguration (Inputs)
open TerminalLatticeSample (boundedPackets bounded_primary bounded_auxiliary)

variable {Γ : List (Fm PTm 1)} (w : RegularWitness) (S : Inputs) (t D : PTm 1)

def withBoundedAddresses : RegularWitness :=
  let a := w.orbit.profile
  let r := w.orbit.selectedRank S t D
  let p := boundedPackets w.frame.cut a.original a.classes a.columns a.coordinates a.group a.support r
  { w with frame := { w.frame with trace := { w.frame.trace with original := p } } }

theorem bounded_addresses
    (ranks : Γ ⊢[PRAAx] le one (w.orbit.selectedRank S t D) ⋏
      le (w.orbit.selectedRank S t D) w.orbit.frame.trace.columns)
    (hl : Γ ⊢[PRAAx] le one (length w.frame.cut)) :
    Γ ⊢[PRAAx] (w.withBoundedAddresses S t D).originalAddresses S t D := by
  let a := w.orbit.profile
  exact .andI
    (bounded_auxiliary a.original a.classes a.coordinates a.group a.support hl ranks.andE₂)
    (bounded_primary a.original a.classes a.coordinates a.group a.support hl ranks.andE₁ ranks.andE₂)

theorem bounded_orbit :
    (w.withBoundedAddresses S t D).orbit.orbitData S t D = w.orbit.orbitData S t D := by
  simp only [withBoundedAddresses,orbit,OrbitWitness.orbitData,OrbitWitness.basicData,
    OrbitWitness.sourceShape,OrbitWitness.matrixData]

#print axioms bounded_addresses
#print axioms bounded_orbit

end SpreadRamifiedIndex.RegularWitness

end LeanProofs.IPRA.AnalyticNumberTheory.GRH
