import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalFrameRealizationTransport
import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalFrameOrbitPair
import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalFrameCommonGram
import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalFrameMarkedPair
import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalFrameAxisAgreement
import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalFrameShortTransport
import IPRADerivations.Analysis.LinearAlgebra.Local.RationalKernelFamilyDifferences
import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalFrameSecondAnchor
import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalFrameMeeting

/-! # Lattices for the three residue comparisons

The lifts and the isotropic entries use the same index bound. The
complement lattice is computed from the constraint and a field
scalar. Its index is bounded using the field corank. -/

set_option autoImplicit false
set_option maxHeartbeats 1600000
set_option maxRecDepth 9800

namespace LeanProofs.IPRA.Analysis.RationalLatticeBox

open_ipra
open RationalBlockRank (KernelFamily)
open RationalCosetCode (Family)
open RationalMetricPairing (GramFamily)
open RationalSplitColumn (Motion Padding Closing ProductCoordinates FrameExtension OrbitMap)
open FrameWords (index subst_index)

structure FrameLattices where
  cellRank : PTm 2
  products : PTm 2
  shared : PTm 2
  lift : GramFamily
  motion : Motion
  padding : Padding
  coordinates : PTm 1
  complement : KernelFamily
  isotropic : Family
  closing : Closing
  decoder : ProductCoordinates
  extension : FrameExtension

namespace FrameLattices

variable {q : ℕ} {Γ : List (Fm PTm q)} {C : FrameLattices} {K : PTm 2}
variable {N i k a c t x y z G b n j f : PTm q}

def words (C : FrameLattices) : FrameWords :=
  ⟨C.cellRank,C.products,C.lift.family.labels,C.complement.family.labels,C.shared,C.isotropic.labels⟩

def regular (C : FrameLattices) (z b n j f : PTm q) :=
  let Q := index b n f
  C.lift.checks n z Q ⋏ C.complement.checks n z Q j ⋏ C.isotropic.regular (n*n) z Q

def aligned (C : FrameLattices) (z y : PTm q) :=
  C.lift.sameInput z y ⋏ C.complement.sameInput z y ⋏ C.isotropic.aligned z y ⋏
    inst1 C.coordinates y ≐ inst1 C.coordinates z ⋏
    inst1 C.motion.dimension y ≐ inst1 C.motion.dimension z ⋏ C.padding.same C.complement z y ⋏
    C.decoder.common C.motion z y ⋏ C.closing.fixed C.padding z y ⋏
    C.extension.common C.motion C.complement z y ⋏ C.motion.common z y

def ready (C : FrameLattices) (z b n j f : PTm q) :=
  C.regular z b n j f ⋏ C.motion.setup C.lift z ⋏ C.motion.realizes C.lift n z z ⋏
    C.padding.checks C.motion C.complement (inst1 C.coordinates z) n z ⋏
    C.closing.data C.motion C.padding C.complement C.isotropic n z ⋏
    C.decoder.reads C.products C.coordinates C.motion C.complement C.padding n (two*f) z

def recorded (C : FrameLattices) (z a n : PTm q) :=
  C.motion.moved C.lift n z a ⋏ C.motion.read C.lift C.complement (inst1 C.coordinates z) n z a ⋏
    C.padding.short C.motion C.lift C.complement (inst1 C.coordinates z) n z z a

def settled (C : FrameLattices) (z a c n : PTm q) :=
  C.motion.moved C.lift n z a ⋏
    C.padding.realigned C.motion C.lift C.complement (inst1 C.coordinates z)
      (C.complement.multipliers n z c) n z c a

def upper (C : FrameLattices) (i x n f t : PTm q) :=
  C.closing.row C.motion C.padding C.complement C.isotropic C.shared
    (inst2 C.cellRank i x) n (two*f) (pairT i x) (pairT t x)

def extended (C : FrameLattices) (i x n a c : PTm q) :=
  C.extension.reads C.closing C.motion C.lift C.padding C.complement n
    (pairT i x) (pairT a x) (pairT c x)

/-- Frame-set separation evaluated on the two computed products. -/
def separated (C : FrameLattices) (i k x a c n : PTm q) :=
  OrbitMap.collision C.closing C.motion C.lift C.padding C.complement C.isotropic
    n (pairT i x) (pairT k x) (pairT a x) (pairT c x) ⟶ i ≐ k

def identify (C : FrameLattices) (i k x a c n f : PTm q) :=
  let z := pairT i x
  let y := pairT k x
  C.separated i k x a c n ⋏
    (inst2 C.cellRank i x ≐ inst2 C.cellRank k x ⟶ same C.products (n*n) z y (two*f) ⟶
      C.aligned z y)

ipra_subst regular [Family.subst_regular,GramFamily.subst_checks,KernelFamily.subst_checks,subst_index]
ipra_subst aligned [subst_inst1,Family.subst_aligned,GramFamily.subst_sameInput,KernelFamily.subst_sameInput,
  Padding.subst_same,ProductCoordinates.subst_common,Closing.subst_fixed,FrameExtension.subst_common,
  Motion.subst_common]
ipra_subst ready [subst_regular,Motion.subst_setup,Motion.subst_realizes,Padding.subst_checks,
  Closing.subst_data,ProductCoordinates.subst_reads,subst_inst1]
ipra_subst recorded [Motion.subst_moved,Motion.subst_read,Padding.subst_short,subst_inst1]
ipra_subst settled [Motion.subst_moved,Padding.subst_realigned,KernelFamily.subst_multipliers,subst_inst1]
ipra_subst upper [Closing.subst_row,subst_inst2]
ipra_subst extended [FrameExtension.subst_reads]
ipra_subst separated [OrbitMap.subst_collision]
ipra_subst identify [subst_same,subst_aligned,subst_separated]

theorem move (hi : Γ ⊢[PRAAx] C.ready (pairT i x) b n j f)
    (hk : Γ ⊢[PRAAx] C.ready (pairT k x) b n j f)
    (ri : Γ ⊢[PRAAx] C.motion.read C.lift C.complement (inst1 C.coordinates (pairT i x)) n (pairT i x) z)
    (rk : Γ ⊢[PRAAx] C.motion.read C.lift C.complement (inst1 C.coordinates (pairT k x)) n (pairT k x) y)
    (geom : Γ ⊢[PRAAx] C.identify i k x a c n f)
    (eq : Γ ⊢[PRAAx] C.words.initial i k x b n f) :
    Γ ⊢[PRAAx] C.motion.moved C.lift n (pairT i x) (pairT k x) := by
  have step := (geom.andE₂.impE eq.andE₁).impE eq.andE₂.andE₁
  unfold aligned at step
  ipra_rcases step as ⟨lift,basis,_,coord,dim,_,decoder,_,_,target⟩
  have l := hi.andE₂.andE₂.andE₂
  have r := hk.andE₂.andE₂.andE₂
  have low := ProductCoordinates.lower l.andE₂.andE₂ r.andE₂.andE₂ decoder basis eq.andE₂.andE₁
  have other := Motion.realize_other hk.andE₂.andE₂.andE₁ target lift basis coord dim ri rk
    l.andE₁ r.andE₁ low
  have left := hi.andE₁.andE₁
  have right := hk.andE₁.andE₁
  have residues := Family.equivalent_of_agree (GramFamily.regular left)
    (GramFamily.regular right) (GramFamily.aligned lift) eq.andE₂.andE₂
  exact Motion.act hi.andE₂.andE₁ (GramFamily.recover (GramFamily.differences_of_labels left residues))
    hi.andE₂.andE₂.andE₁ other

theorem settle (hi : Γ ⊢[PRAAx] C.ready (pairT i x) b n j f)
    (hk : Γ ⊢[PRAAx] C.regular (pairT k x) b n j f)
    (geom : Γ ⊢[PRAAx] C.identify i k x a c n f)
    (mi : Γ ⊢[PRAAx] C.recorded (pairT i x) (pairT a x) n)
    (mk : Γ ⊢[PRAAx] C.recorded (pairT k x) (pairT a x) n)
    (eq : Γ ⊢[PRAAx] C.words.initial i k x b n f)
    (comp : Γ ⊢[PRAAx] LeanProofs.IPRA.Foundations.ResidueWords.agree C.words.residue n
      (pairT i x) (pairT k x) (pw (index b n f) j)) :
    Γ ⊢[PRAAx] C.settled (pairT i x) (pairT a x) (pairT k x) n := by
  have align := (geom.andE₂.impE eq.andE₁).impE eq.andE₂.andE₁
  have basis := align.andE₂.andE₁
  have rest := align.andE₂.andE₂
  ipra_rcases rest as ⟨_,coord,dim,pad,_⟩
  refine .andI mi.andE₁ ?_
  have left := hi.andE₁.andE₂.andE₁
  have right := hk.andE₂.andE₁
  have ry := mk.andE₂
  ipra_rw [coord] at ry using [Motion.subst_read,Padding.subst_short,subst_inst1]
  refine Padding.realign hi.andE₂.andE₁ mi.andE₂.andE₁ hi.andE₂.andE₂.andE₂.andE₁ left mi.andE₂.andE₂
    (Padding.transport pad basis dim ry.andE₂) ?_
  refine Motion.divide mi.andE₂.andE₁ ry.andE₁ dim mi.andE₁ mk.andE₁ basis ?_
  exact KernelFamily.differences_of_labels left basis (Family.equivalent_of_agree
    (KernelFamily.regular_of_checks left) (KernelFamily.regular_of_checks right)
    (KernelFamily.aligned_of_same basis) comp)

theorem unique (hi : Γ ⊢[PRAAx] C.ready (pairT i x) b n j f)
    (hk : Γ ⊢[PRAAx] C.ready (pairT k x) b n j f)
    (geom : Γ ⊢[PRAAx] C.identify i k x a c n f)
    (mi : Γ ⊢[PRAAx] C.settled (pairT i x) (pairT a x) (pairT c x) n)
    (mk : Γ ⊢[PRAAx] C.settled (pairT k x) (pairT a x) (pairT c x) n)
    (ei : Γ ⊢[PRAAx] C.extended i x n a c) (ek : Γ ⊢[PRAAx] C.extended k x n a c)
    (ui : Γ ⊢[PRAAx] C.upper i x n f t) (uk : Γ ⊢[PRAAx] C.upper k x n f t)
    (eq : Γ ⊢[PRAAx] C.words.matchesFrame i k x b n j f) : Γ ⊢[PRAAx] i ≐ k := by
  unfold FrameWords.matchesFrame at eq
  ipra_rcases eq as ⟨rank,prod,_,_,shared,iso⟩
  have basis := (geom.andE₂.impE rank).impE prod
  unfold aligned at basis
  ipra_rcases basis as ⟨_,common,labels,coord,dim,pad,decoder,fix,ext,_⟩
  have left := hi.andE₂.andE₂.andE₂
  have right := hk.andE₂.andE₂.andE₂
  ipra_rcases left as ⟨px,data,l⟩
  ipra_rcases right as ⟨py,_,r⟩
  have mid := ProductCoordinates.middle l r hi.andE₂.andE₁ hk.andE₂.andE₁ px py mi.andE₂ mk.andE₂
    decoder common coord dim prod
  have low := ProductCoordinates.lower l r decoder common prod
  have deg := common.andE₂.andE₂.andE₂.andE₂
  have views := FrameExtension.views ei ek ext deg dim mid pad.andE₁ low
  have pair := Closing.combine ui uk fix pad rank shared views
  refine geom.andE₁.impE (OrbitMap.collide mi.andE₁ mi.andE₂ mk.andE₁ mk.andE₂ deg dim ?_)
  refine Closing.meet px hi.andE₁.andE₂.andE₁ data mid low pair ?_
  exact Family.equivalent_of_agree hi.andE₁.andE₂.andE₂ hk.andE₁.andE₂.andE₂ labels iso

#print axioms move
#print axioms settle
#print axioms unique

end FrameLattices
end LeanProofs.IPRA.Analysis.RationalLatticeBox
