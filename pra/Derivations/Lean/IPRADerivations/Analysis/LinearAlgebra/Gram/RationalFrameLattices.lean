import IPRADerivations.Analysis.LinearAlgebra.Local.RationalLatticeAgreement
import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalFrameWordCount


/-! # Lattices for the three residue comparisons

The lifts and the isotropic entries use the same index bound. The
complement uses its corank power. All three label programs are
computed from integral columns and the respective lattice bases. -/

set_option autoImplicit false
set_option maxHeartbeats 820000
set_option maxRecDepth 9800

namespace LeanProofs.IPRA.Analysis.RationalLatticeBox

open_ipra
open RationalCosetCode (Family)
open FrameWords (index subst_index)

structure FrameLattices where
  cellRank : PTm 2
  products : PTm 2
  shared : PTm 2
  lift : Family
  complement : Family
  isotropic : Family

namespace FrameLattices

variable {q : ℕ} {Γ : List (Fm PTm q)} {C : FrameLattices} {K : PTm 2}
variable {N i k x y z G b n j f : PTm q}

def words (C : FrameLattices) : FrameWords :=
  ⟨C.cellRank,C.products,C.lift.labels,C.complement.labels,C.shared,C.isotropic.labels⟩

def regular (C : FrameLattices) (z b n j f : PTm q) :=
  let Q := index b n f
  C.lift.regular n z Q ⋏ C.complement.regular n z (pw Q j) ⋏ C.isotropic.regular (n*n) z Q

def aligned (C : FrameLattices) (z y : PTm q) :=
  C.lift.aligned z y ⋏ C.complement.aligned z y ⋏ C.isotropic.aligned z y

def equivalent (C : FrameLattices) (z y n : PTm q) :=
  C.lift.equivalent n z y ⋏ C.complement.equivalent n z y ⋏ C.isotropic.equivalent (n*n) z y

def identify (C : FrameLattices) (i k x n f : PTm q) :=
  let z := pairT i x
  let y := pairT k x
  inst2 C.cellRank i x ≐ inst2 C.cellRank k x ⟶ same C.products (n*n) z y (two*f) ⟶
    C.aligned z y ⋏
      (same C.shared (n*n) z y (two*f) ⟶ C.equivalent z y n ⟶ i ≐ k)

ipra_subst regular [Family.subst_regular,subst_index]
ipra_subst aligned [Family.subst_aligned]
ipra_subst equivalent [Family.subst_equivalent]
ipra_subst identify [subst_same,subst_aligned,subst_equivalent]

theorem unique (hi : Γ ⊢[PRAAx] C.regular (pairT i x) b n j f)
    (hk : Γ ⊢[PRAAx] C.regular (pairT k x) b n j f)
    (geom : Γ ⊢[PRAAx] C.identify i k x n f)
    (eq : Γ ⊢[PRAAx] C.words.matchesFrame i k x b n j f) : Γ ⊢[PRAAx] i ≐ k := by
  unfold FrameWords.matchesFrame at eq
  ipra_rcases eq as ⟨rank,prod,lift,comp,shared,iso⟩
  have step := (geom.impE rank).impE prod
  have a := step.andE₁
  refine (step.andE₂.impE shared).impE (.andI ?_ (.andI ?_ ?_))
  · exact Family.equivalent_of_agree hi.andE₁ hk.andE₁ a.andE₁ lift
  · exact Family.equivalent_of_agree hi.andE₂.andE₁ hk.andE₂.andE₁ a.andE₂.andE₁ comp
  · exact Family.equivalent_of_agree hi.andE₂.andE₂ hk.andE₂.andE₂ a.andE₂.andE₂ iso

#print axioms unique

end FrameLattices
end LeanProofs.IPRA.Analysis.RationalLatticeBox
