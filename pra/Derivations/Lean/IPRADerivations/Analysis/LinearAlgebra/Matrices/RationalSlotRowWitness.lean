import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalOrbitLiftTest
import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalSectionRows
import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalSlotImage

/-! # Row witnesses for cancellation at every tensor slot

The inner inverse computes a row factorization separately at each
slot. Any family of factorizations suffices to verify the computed
test. If S kills W, the test then gives cancellation of W in every
slot, with the final factor of width B untouched. -/

set_option autoImplicit false
set_option maxHeartbeats 840000
set_option maxRecDepth 19000

namespace LeanProofs.IPRA.Analysis.RationalTensorPower

open_ipra
open RationalBlockTriangular (zeroMat subst_zeroMat)
open RationalInnerInverse (inRows subst_inRows rows_of_factor rows_kill)
open RationalKroneckerProduct (matKron_congr_matEq matKron_zero_left matKron_zero_right)
open RationalMatrixAlgebra

variable {n : ℕ} {Γ : List (Fm PTm n)} {D S W l m f B j : PTm n}

def slotRows (D S l m f B : PTm n) :=
  let N := pw (Syn.shift m) (Syn.shift f)*Syn.shift B
  Fm.all (lt (var 0) (Syn.shift f) ⟶
    inRows (tensorSlot (Syn.shift S) (Syn.shift m) (Syn.shift f) (Syn.shift B) (var 0))
      (Syn.shift D) N N (Syn.shift l))

def slotFactors (V : PTm 2) (D S l m f B x : PTm n) :=
  let N := pw (Syn.shift m) (Syn.shift f)*Syn.shift B
  Fm.all (lt (var 0) (Syn.shift f) ⟶
    matEq (Syn.shift D) (matMul (inst2 V (var 0) (Syn.shift x))
      (tensorSlot (Syn.shift S) (Syn.shift m) (Syn.shift f) (Syn.shift B) (var 0))
      (Syn.shift l) N N) (Syn.shift l) N)

ipra_subst slotRows [Syn.subst_shift,Syn.shift_subst,subst_inRows,subst_tensorSlot,subst_ap2]
ipra_subst slotFactors [Syn.subst_shift,Syn.shift_subst,subst_matEq,subst_matMul,
  subst_inst2,subst_tensorSlot,subst_ap2]

theorem slotRows_at (h : Γ ⊢[PRAAx] slotRows D S l m f B) (hj : Γ ⊢[PRAAx] lt j f) :
    let N := pw m f*B
    Γ ⊢[PRAAx] inRows (tensorSlot S m f B j) D N N l := by
  ipra_elim h at j with [hj] using [slotRows,subst_inRows,subst_tensorSlot,subst_ap2]

theorem slotRows_of_factor (V : PTm 2) (x : PTm n)
    (h : Γ ⊢[PRAAx] slotFactors V D S l m f B x) :
    Γ ⊢[PRAAx] slotRows D S l m f B := by
  dsimp only [slotRows]
  ipra_enter [hj] using [subst_inRows,subst_tensorSlot,subst_ap2]
  exact rows_of_factor (h.allOpen.wk.impE hj)

theorem tensorSlot_zero (m B : PTm n) (hj : Γ ⊢[PRAAx] lt j f) :
    let N := pw m f*B
    Γ ⊢[PRAAx] matEq (tensorSlot (zeroMat m m) m f B j) (zeroMat N N) N N := by
  dsimp only
  ipra_rw [tensorSlot_size m B hj] using [subst_matEq,subst_zeroMat]
  let a := pw m j
  let b := pw m (monus f (succ j))*B
  exact matEq_trans (matKron_congr_matEq (matEq_refl (identityMat a) a a)
    (matKron_zero_left (identityMat b) m m b b)) (matKron_zero_right _ _ _ _ _)

theorem killsSlots_of_slotRows (h : Γ ⊢[PRAAx] slotRows D S l m f B)
    (e : Γ ⊢[PRAAx] matEq (matMul S W m m m) (zeroMat m m) m m) :
    Γ ⊢[PRAAx] killsSlots D W l m f B := by
  dsimp only [killsSlots]
  ipra_enter [hj] with [h,e] using
    [subst_slotRows,subst_tensorSlot,subst_matEq,subst_matMul,subst_zeroMat,subst_ap2]
  ipra_scope j sh Δ shifting [m,B]
  exact rows_kill (slotRows_at h hj)
    (matEq_trans (tensorSlot_mul B' hj e) (tensorSlot_zero m' B' hj))

#print axioms slotRows_at
#print axioms slotRows_of_factor
#print axioms tensorSlot_zero
#print axioms killsSlots_of_slotRows

end LeanProofs.IPRA.Analysis.RationalTensorPower
