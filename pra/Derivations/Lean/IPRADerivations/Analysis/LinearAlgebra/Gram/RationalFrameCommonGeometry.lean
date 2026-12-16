import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalFrameSingleChecks
import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalFrameSingleLift
import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalFrameCommonFields

/-! # Pairwise geometry from two individual frames at one reference -/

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

variable {y : PTm q}

theorem geometry_of_single (a c : PTm q)
    (l : Γ ⊢[PRAAx] C.singleData D X J N x z b j f)
    (r : Γ ⊢[PRAAx] C.singleData D Y J N y z b j f) :
    Γ ⊢[PRAAx] geometry D X Y C.closing C.motion C.lift C.padding C.complement C.isotropic
      N x y a c := by
  unfold singleData singleLift at l r
  ipra_rcases l as ⟨lx,sl,sx,srcx,level,pos,ref,adm⟩
  ipra_rcases r as ⟨ly,sr,sy,srcy,_,_,_,adm'⟩
  unfold ready at lx ly
  ipra_rcases lx as ⟨_,setup,_,pad,closing,_⟩
  ipra_rcases ly as ⟨_,setup',_,pad',closing',_⟩
  have common := FrameChoice.shared_via sx sy
  have full := OrbitMap.full_of_data y a c setup pad closing sl
  have normal := OrbitMap.normal_of_data a c setup' pad' closing' sr
  have other := FrameChoice.admissible_at_source common adm'
  exact .andI common (.andI srcx (.andI srcy (.andI full (.andI normal
    (.andI level (.andI pos (.andI ref (.andI adm other))))))))

#print axioms geometry_of_single

end LeanProofs.IPRA.Analysis.RationalLatticeBox.FrameLattices
