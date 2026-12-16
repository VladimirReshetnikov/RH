import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalFrameShortTransport
import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalFrameMarkedData

/-! # Read both tests on the upper difference from two rows -/

set_option autoImplicit false
set_option maxHeartbeats 650000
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

theorem from_rows (left : Γ ⊢[PRAAx] Z.row C P F I D k N h x t)
    (right : Γ ⊢[PRAAx] Z.row C P F I D l N h y t)
    (fix : Γ ⊢[PRAAx] Z.fixed P x y) (pad : Γ ⊢[PRAAx] P.same F x y)
    (rank : Γ ⊢[PRAAx] k ≐ l) (cols : Γ ⊢[PRAAx] same D (N*N) x y h) :
    let E := inst1 F.fieldData x
    let L := inst1 Z.pairing x
    let R := inst1 Z.upper x
    let S := inst1 Z.upper y
    let r := N*h
    Γ ⊢[PRAAx] sharedOrTop R S (inst1 P.adjugate x) (inst1 P.matrix x)
      (linear E (inst1 C.lower x) N N h) (inst1 Z.selector x) r (inst1 P.cutoff x) ⋏
      matEq (matSub R S r r) (matSub (array I E L N h x) (array I E L N h y) r r) r r := by
  unfold fixed at fix
  unfold Padding.same at pad
  ipra_rcases fix as ⟨pairing,sel,adj⟩
  ipra_rcases pad as ⟨field,mat,_,cut,_⟩
  unfold row at right
  ipra_rcases right as ⟨_,tail,off⟩
  ipra_rw [field,pairing] at off using [subst_inst1,subst_array,subst_matEq,subst_matSub]
  ipra_rw [← rank,field,mat,cut,pairing,sel,adj] at tail using
    [subst_inst1,subst_marked,subst_linear,subst_array]
  have eq := RationalGrid.array_same (N := N) (x := x) (y := y) (h := h) {I with points := D}
    (inst1 F.fieldData x) (inst1 Z.pairing x) cols
  exact .andI (marked_pair left.andE₂.andE₁ tail eq) (common_offset left.andE₂.andE₂ off)

#print axioms from_rows

end LeanProofs.IPRA.Analysis.RationalSplitColumn.Closing
