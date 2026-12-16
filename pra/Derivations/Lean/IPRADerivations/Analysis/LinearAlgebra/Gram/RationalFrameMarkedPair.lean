import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalFrameMarkedTail

/-! # Combine the upper tests with restriction and the extended Gram equality -/

set_option autoImplicit false
set_option maxHeartbeats 1700000
set_option maxRecDepth 12500

namespace LeanProofs.IPRA.Analysis.RationalSplitColumn.Closing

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
variable {D : PTm 2} {k l N h x y a c t : PTm n}

def views (Z : Closing) (C : Motion) (W : GramFamily) (P : Padding) (F : KernelFamily)
    (N x y a c : PTm n) :=
  let h := inst1 F.degree x
  let r := N*h
  let d := inst1 C.dimension x
  let G := inst1 C.metric x
  let R := inst1 Z.upper x
  let S := inst1 Z.upper y
  let A := inst1 Z.middle x
  let J := linear (inst1 F.fieldData x) (inst1 C.lower x) N N h
  let H := inject N h (inst1 F.unit x)
  matEq (matMul R H r r N) (P.upperAfter C W F N x a c) r N ⋏
    matEq (matMul S H r r N) (P.upperAfter C W F N y a c) r N ⋏
    matEq (matMul A H d r N) (P.middleAfter C W F N x a c) d N ⋏
    matEq (form G R A J r d r) (form G S A J r d r) r r

ipra_subst views [subst_inst1,subst_matEq,subst_matMul,subst_linear,subst_inject,subst_form,
  Padding.subst_upperAfter,Padding.subst_middleAfter]

theorem combine (left : Γ ⊢[PRAAx] Z.row C P F I D k N h x t)
    (right : Γ ⊢[PRAAx] Z.row C P F I D l N h y t)
    (fix : Γ ⊢[PRAAx] Z.fixed P x y) (pad : Γ ⊢[PRAAx] P.same F x y)
    (rank : Γ ⊢[PRAAx] k ≐ l) (cols : Γ ⊢[PRAAx] same D (N*N) x y h)
    (v : Γ ⊢[PRAAx] Z.views C W P F N x y a c) : Γ ⊢[PRAAx] Z.comparison C W P F I N x y a c := by
  have pair := from_rows left right fix pad rank cols
  ipra_rw [← left.andE₁] at pair using
    [subst_inst1,subst_sharedOrTop,subst_linear,subst_matEq,subst_matSub,subst_array]
  unfold views at v
  ipra_rcases v as ⟨u,w,m,g⟩
  exact .andI u (.andI w (.andI m (.andI g pair)))

#print axioms combine

end LeanProofs.IPRA.Analysis.RationalSplitColumn.Closing
