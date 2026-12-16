import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalFrameCosetBasis

/-! # Extract inverse maps from a collision with two independent matrix scores -/

set_option autoImplicit false
set_option maxHeartbeats 1300000
set_option maxRecDepth 12500

namespace LeanProofs.IPRA.Analysis.RationalLatticeBox.FrameLattices

open_ipra
open RationalSplitColumn.FrameChoice (Data Lift comparison)
open RationalSplitColumn

variable {q : ℕ} {Γ : List (Fm PTm q)} {C : FrameLattices} {K : PTm 2}
variable {N i k x G b n j f : PTm q}

open LeanProofs.IPRA.Foundations.BoundedSyntax (holdSecond onRows onRows_compare)
open FrameChoice (Ballot geometry ballotAt)


variable {D : Data q} {X Y : Lift q} {z a c r J : PTm q}
open FrameChoice (definite admissible reference)

open OrbitMap (coordinateData coordinateAction)
open FrameChoice (Representative imageChecks admissible_of_image)

variable {R : Coordinates q} {V : Representative q}

open RationalDeterminantPrimeIntegral (integerMatrix subst_integerMatrix)

open FrameChoice (formAt)
open OrbitMap (collision normal full)

variable {y s t ctx m : PTm q} {P : CosetTable}

theorem change_of_collision
    (l : Γ ⊢[PRAAx] C.scoreData D X s J N x z b j f)
    (r : Γ ⊢[PRAAx] C.scoreData D Y t J N y z b j f)
    (e : Γ ⊢[PRAAx] collision C.closing C.motion C.lift C.padding C.complement C.isotropic N x y a c) :
    Γ ⊢[PRAAx] C.sourceChange D X Y s t N x y a c := by
  unfold scoreData singleData singleLift at l r
  ipra_rcases l as ⟨lx,sl,sx,srcx,level,_,_,adm⟩
  ipra_rcases r as ⟨ly,sr,sy,srcy,_,_,_,adm'⟩
  unfold ready at lx ly
  ipra_rcases lx as ⟨_,setup,_,pad,closing,_⟩
  ipra_rcases ly as ⟨_,setup',_,pad',closing',_⟩
  have common := FrameChoice.shared_via sx sy
  have u := OrbitMap.full_of_data y a c setup pad closing sl
  have v := OrbitMap.normal_of_data a c setup' pad' closing' sr
  have other := FrameChoice.admissible_at_source common adm'
  have left := basis_of_admissible adm
  have right := basis_of_admissible other
  have hm : Γ ⊢[PRAAx] le one (inst1 C.motion.level x) := by ipra_le! with [level]
  let V := normal C.motion C.lift C.padding C.complement N y a c
  have allowed := OrbitMap.change_reference (U := V) common e.andE₂.andE₁
  have fix := (OrbitMap.collision_factors common srcx srcy e).andE₂.andE₁
  exact .andI hm (.andI left (.andI right
    (residue_equiv_of_fixed hm e.andE₁.andE₁ allowed.andE₁ left right
      (OrbitMap.full_compatible u) (OrbitMap.compatible_at_source common v)
      adm.andE₂.andE₂.andE₁.andE₁ other.andE₂.andE₂.andE₁.andE₁ fix)))

#print axioms change_of_collision

end LeanProofs.IPRA.Analysis.RationalLatticeBox.FrameLattices
