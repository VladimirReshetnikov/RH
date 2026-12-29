import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalImageProjector
import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalNestedSpans
import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalSlotComplement

/-! # Testing the original columns at a tensor slot

Insertion in a fixed slot preserves matrix products. Thus a row
annihilating a table in that slot also annihilates every matrix
factoring through the table, including the projector onto its image. -/

set_option autoImplicit false
set_option maxHeartbeats 780000
set_option maxRecDepth 17000

namespace LeanProofs.IPRA.Analysis.RationalTensorPower

open_ipra
open RationalBlockTriangular (matMul_zero_left subst_zeroMat)
open RationalIdentityMetric (sym pivots)
open RationalImageProjector (image)
open RationalKroneckerProduct (matKron matKron_congr_matEq matMul_matKron)
open RationalMatrixAlgebra

variable {n : ℕ} {Γ : List (Fm PTm n)} {D W V P l m f B j : PTm n}

theorem tensorSlot_size (m B : PTm n) (hj : Γ ⊢[PRAAx] lt j f) :
    Γ ⊢[PRAAx] pw m f*B ≐ pw m j*(m*(pw m (monus f (succ j))*B)) := by
  have h := (congrAp2 powF (eq_add_of_le (a := succ j) hj) (.eqRefl m)).eqTrans
    ((pw_add _ _ _).eqTrans (congrMul (pw_succ m j) (.eqRefl _)))
  exact (congrMul h (.eqRefl B)).eqTrans ((mul_assoc _ _ _).eqTrans (mul_assoc _ _ _))

theorem slotBlock_mul (a b : PTm n) (e : Γ ⊢[PRAAx] matEq (matMul W V m m m) P m m) :
    let N := a*(m*b)
    Γ ⊢[PRAAx] matEq (matMul (slotBlock W a m b) (slotBlock V a m b) N N N)
      (slotBlock P a m b) N N := by
  intro N
  let I := identityMat a
  let J := identityMat b
  let K := fun X => matKron X J m m b b
  have inner : Γ ⊢[PRAAx] matEq (matMul (K W) (K V) (m*b) (m*b) (m*b)) (K P) (m*b) (m*b) :=
    matEq_trans (matMul_matKron W J V J m m m b b b)
      (matKron_congr_matEq e (matMul_id_left J b b))
  exact matEq_trans (matMul_matKron I (K W) I (K V) a a a (m*b) (m*b) (m*b))
    (matKron_congr_matEq (matMul_id_left I a a) inner)

theorem tensorSlot_mul (B : PTm n) (hj : Γ ⊢[PRAAx] lt j f)
    (e : Γ ⊢[PRAAx] matEq (matMul W V m m m) P m m) :
    let N := pw m f*B
    Γ ⊢[PRAAx] matEq (matMul (tensorSlot W m f B j) (tensorSlot V m f B j) N N N)
      (tensorSlot P m f B j) N N := by
  dsimp only
  ipra_rw [tensorSlot_size m B hj] using [subst_matEq,subst_matMul]
  exact slotBlock_mul (pw m j) (pw m (monus f (succ j))*B) e

theorem killsSlots_of_factor (h : Γ ⊢[PRAAx] killsSlots D W l m f B)
    (e : Γ ⊢[PRAAx] matEq (matMul W V m m m) P m m) :
    Γ ⊢[PRAAx] killsSlots D P l m f B := by
  dsimp only [killsSlots]
  ipra_enter [hj] with [h,e] using
    [subst_killsSlots,subst_tensorSlot,subst_matEq,subst_matMul,subst_zeroMat,subst_ap2]
  ipra_scope j sh Δ shifting [B]
  exact ipra_chain matEq_trans [
    matMul_congr_right _ _ _ _ (matEq_symm (tensorSlot_mul B' hj e)),
    matMul_replace_left _ _ (killsSlots_at h hj), matMul_zero_left _ _ _ _]

theorem killsSlots_span (h : Γ ⊢[PRAAx] killsSlots D W l m f B) :
    Γ ⊢[PRAAx] killsSlots D (span W m m) l m f B :=
  killsSlots_of_factor h (image W m (sym m) (pivots m)).andE₂.andE₁

#print axioms tensorSlot_size
#print axioms slotBlock_mul
#print axioms tensorSlot_mul
#print axioms killsSlots_of_factor
#print axioms killsSlots_span

end LeanProofs.IPRA.Analysis.RationalTensorPower
