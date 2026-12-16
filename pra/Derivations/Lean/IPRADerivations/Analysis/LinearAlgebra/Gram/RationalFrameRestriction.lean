import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalFrameExtension

/-! # Restrictions and agreement of the extended middle blocks -/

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

theorem restrict (row : Γ ⊢[PRAAx] M.reads Z C W P F N x a c) :
    let h := inst1 F.degree x
    let r := N*h
    let d := inst1 C.dimension x
    let H := inject N h (inst1 F.unit x)
    Γ ⊢[PRAAx] matEq (matMul (inst1 Z.upper x) H r r N) (P.upperAfter C W F N x a c) r N ⋏
      matEq (matMul (inst1 Z.middle x) H d r N) (P.middleAfter C W F N x a c) d N := by
  unfold reads at row
  ipra_rcases row as ⟨u,v,r,s,_⟩
  exact .andI (recover u r) (recover v s)

theorem middle_eq (left : Γ ⊢[PRAAx] M.reads Z C W P F N x a c)
    (right : Γ ⊢[PRAAx] M.reads Z C W P F N y a c)
    (maps : Γ ⊢[PRAAx] M.common C F x y)
    (deg : Γ ⊢[PRAAx] inst1 F.degree y ≐ inst1 F.degree x)
    (dim : Γ ⊢[PRAAx] inst1 C.dimension y ≐ inst1 C.dimension x)
    (mid : Γ ⊢[PRAAx] matEq (P.middleAfter C W F N x a c) (P.middleAfter C W F N y a c)
      (inst1 C.dimension x) N) :
    Γ ⊢[PRAAx] matEq (inst1 Z.middle x) (inst1 Z.middle y) (inst1 C.dimension x) (N*inst1 F.degree x) := by
  unfold reads at right
  ipra_rcases right as ⟨_,_,_,read,_⟩
  ipra_rw [deg,dim,maps.andE₂.andE₂.andE₁] at read using
    [subst_inst1,subst_matEq,subst_extend,Padding.subst_middleAfter]
  exact matEq_trans left.andE₂.andE₂.andE₂.andE₁
    (matEq_trans (extend_congr _ _ _ mid) (matEq_symm read))

#print axioms restrict
#print axioms middle_eq

end FrameExtension
end LeanProofs.IPRA.Analysis.RationalSplitColumn
