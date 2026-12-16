import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalFrameRestriction

/-! # The common Gram matrix supplies the extended comparison -/

set_option autoImplicit false
set_option maxHeartbeats 1700000
set_option maxRecDepth 12500

namespace LeanProofs.IPRA.Analysis.RationalSplitColumn

open_ipra
open RationalBlockRank (KernelFamily)
open RationalCosetCode (Family)
open RationalGrid (array subst_array)
open RationalMatrixAlgebra
open RationalMatrixTraceAndProjectors (matSub subst_matSub)
open RationalMetricPairing (GramFamily)
open RationalLatticeBox (same subst_same)

variable {n : ℕ} {Γ : List (Fm PTm n)}
variable {Z : Closing} {C : Motion} {F : KernelFamily} {P : Padding} {I : Family} {W : GramFamily}

namespace FrameExtension

variable {M : FrameExtension} {N x y a c : PTm n}

theorem views (left : Γ ⊢[PRAAx] M.reads Z C W P F N x a c)
    (right : Γ ⊢[PRAAx] M.reads Z C W P F N y a c)
    (maps : Γ ⊢[PRAAx] M.common C F x y)
    (deg : Γ ⊢[PRAAx] inst1 F.degree y ≐ inst1 F.degree x)
    (dim : Γ ⊢[PRAAx] inst1 C.dimension y ≐ inst1 C.dimension x)
    (mid : Γ ⊢[PRAAx] matEq (P.middleAfter C W F N x a c) (P.middleAfter C W F N y a c)
      (inst1 C.dimension x) N)
    (field : Γ ⊢[PRAAx] inst1 F.fieldData y ≐ inst1 F.fieldData x)
    (low : Γ ⊢[PRAAx] matEq (inst1 C.lower x) (inst1 C.lower y) (N*inst1 F.degree x) N) :
    Γ ⊢[PRAAx] Z.views C W P F N x y a c := by
  have l := restrict left
  have r := (restrict right).andE₁
  ipra_rw [deg,maps.andE₁] at r using
    [subst_inst1,subst_matEq,subst_matMul,subst_inject,Padding.subst_upperAfter]
  refine .andI l.andE₁ (.andI r (.andI l.andE₂ ?_))
  have m := middle_eq left right maps deg dim mid
  have j := linear_congr (inst1 F.fieldData x) low
  unfold common at maps
  ipra_rcases maps as ⟨_,g,_,target⟩
  unfold reads at right
  ipra_rcases right as ⟨_,_,_,_,gram⟩
  ipra_rw [deg,dim,field,g,target] at gram using [subst_inst1,subst_matEq,subst_form,subst_linear]
  exact matEq_trans left.andE₂.andE₂.andE₂.andE₂
    (matEq_symm (matEq_trans (form_congr_columns _ _ m j) gram))

#print axioms views

end FrameExtension
end LeanProofs.IPRA.Analysis.RationalSplitColumn
