import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalSlotRowWitness
import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalWeightedMatrixSum

/-! # Finite linear combinations in a tensor slot

Insertion is linear in the middle factor. A weighted sum may therefore
be inserted before or after summing, with the original weight reader.
A fixed right translation can be moved outside the sum as well. -/

set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option maxRecDepth 22000

namespace LeanProofs.IPRA.Analysis.RationalTensorPower

open_ipra
open RationalBlockTriangular (matAdd subst_matAdd matAdd_congr_matEq)
open RationalDivision (rationalEq_refl)
open RationalGreedySubspaceSelection (matSum subst_matSum matSum_zero matSum_succ)
open RationalKroneckerProduct (matKron_congr_matEq matKron_add_left matKron_add_right
  matKron_scale_left matKron_scale_right)
open RationalMatrixAlgebra
open RationalMatrixAverages (weighted weightedBody weighted_at data subst_data)
open RationalMatrixScaling (scaleMat subst_scaleMat scaleMat_congr_matEq)

variable {n : ℕ} {Γ : List (Fm PTm n)} {m f B j k i x y U V : PTm n} {F G : PTm 2}

theorem tensorSlot_congr (B : PTm n) (hj : Γ ⊢[PRAAx] lt j f)
    (e : Γ ⊢[PRAAx] matEq U V m m) :
    let N := pw m f*B
    Γ ⊢[PRAAx] matEq (tensorSlot U m f B j) (tensorSlot V m f B j) N N := by
  dsimp only
  ipra_rw [tensorSlot_size m B hj] using [subst_matEq]
  exact matKron_congr_matEq (matEq_refl _ _ _) (matKron_congr_matEq e (matEq_refl _ _ _))

theorem tensorSlot_add (U V m B : PTm n) (hj : Γ ⊢[PRAAx] lt j f) :
    let N := pw m f*B
    Γ ⊢[PRAAx] matEq (tensorSlot (matAdd U V m m) m f B j)
      (matAdd (tensorSlot U m f B j) (tensorSlot V m f B j) N N) N N := by
  dsimp only
  ipra_rw [tensorSlot_size m B hj] using [subst_matEq,subst_matAdd]
  let a := pw m j
  let b := pw m (monus f (succ j))*B
  exact matEq_trans (matKron_congr_matEq (matEq_refl (identityMat a) a a)
    (matKron_add_left U V (identityMat b) m m b b)) (matKron_add_right _ _ _ _ _ _ _)

theorem tensorSlot_scale (s U m B : PTm n) (hj : Γ ⊢[PRAAx] lt j f) :
    let N := pw m f*B
    Γ ⊢[PRAAx] matEq (tensorSlot (scaleMat s U m m) m f B j)
      (scaleMat s (tensorSlot U m f B j) N N) N N := by
  dsimp only
  ipra_rw [tensorSlot_size m B hj] using [subst_matEq,subst_scaleMat]
  let a := pw m j
  let b := pw m (monus f (succ j))*B
  exact matEq_trans (matKron_congr_matEq (matEq_refl (identityMat a) a a)
    (matKron_scale_left s U (identityMat b) m m b b)) (matKron_scale_right _ _ _ _ _ _ _)

/-- G may be any reader for the inserted terms, including a weighted one. -/
def slotTerms (F G : PTm 2) (k x y m f B j : PTm n) :=
  let N := pw (Syn.shift m) (Syn.shift f)*Syn.shift B
  Fm.all (lt (var 0) (Syn.shift k) ⟶
    matEq (tensorSlot (inst2 F (var 0) (Syn.shift x)) (Syn.shift m) (Syn.shift f)
      (Syn.shift B) (Syn.shift j)) (inst2 G (var 0) (Syn.shift y)) N N)

ipra_subst slotTerms [Syn.subst_shift,Syn.shift_subst,subst_matEq,subst_tensorSlot,subst_inst2,subst_ap2]

theorem slotTerms_at (h : Γ ⊢[PRAAx] slotTerms F G k x y m f B j) (hi : Γ ⊢[PRAAx] lt i k) :
    let N := pw m f*B
    Γ ⊢[PRAAx] matEq (tensorSlot (inst2 F i x) m f B j) (inst2 G i y) N N := by
  ipra_elim h at i with [hi] using [slotTerms,subst_matEq,subst_tensorSlot,subst_inst2,subst_ap2]

theorem tensorSlot_sum_of_terms (hj : Γ ⊢[PRAAx] lt j f)
    (h : Γ ⊢[PRAAx] slotTerms F G k x y m f B j) :
    let N := pw m f*B
    Γ ⊢[PRAAx] matEq (tensorSlot (matSum F k x m) m f B j) (matSum G k y N) N N := by
  dsimp only
  ipra_binduct_upto k using [subst_matEq,subst_matSum,subst_tensorSlot,subst_ap2]
  · exact ipra_chain matEq_trans [tensorSlot_congr B hj (matSum_zero F x m),
      tensorSlot_zero m B hj, matEq_symm (matSum_zero _ _ _)]
  · ipra_step [ih,hi] with [hj,h] using [subst_matEq,subst_matSum,subst_tensorSlot,
      subst_ap2,subst_slotTerms]
    exact ipra_chain matEq_trans [tensorSlot_congr _ hj (matSum_succ F _ _ _),
      tensorSlot_add _ _ _ _ hj, matAdd_congr_matEq ih (slotTerms_at h hi),
      matEq_symm (matSum_succ G _ _ _)]

def slotData (x m f B j : PTm n) := pairT x (pairT (pairT m f) (pairT B j))
ipra_subst slotData [subst_pairT]

def slotFamily (F : PTm 2) : PTm 2 :=
  let mf := fstT (sndT (var 1))
  let Bj := sndT (sndT (var 1))
  tensorSlot (inst2 F (var 0) (fstT (var 1))) (fstT mf) (sndT mf) (fstT Bj) (sndT Bj)

theorem slotFamily_at (F : PTm 2) (x m f B j i : PTm n) :
    Γ ⊢[PRAAx] inst2 (slotFamily F) i (slotData x m f B j) ≐ tensorSlot (inst2 F i x) m f B j := by
  ipra_eval! [slotFamily,slotData,subst_tensorSlot,subst_inst2]

theorem tensorSlot_sum (F : PTm 2) (k x m B : PTm n) (hj : Γ ⊢[PRAAx] lt j f) :
    let N := pw m f*B
    Γ ⊢[PRAAx] matEq (tensorSlot (matSum F k x m) m f B j)
      (matSum (slotFamily F) k (slotData x m f B j) N) N N := by
  refine tensorSlot_sum_of_terms hj ?_
  dsimp only [slotTerms]
  ipra_enter [_hi] using [subst_matEq,subst_tensorSlot,subst_inst2,subst_slotData,subst_ap2]
  exact matEq_of_eq (slotFamily_at F _ _ _ _ _ _).eqSymm

theorem tensorSlot_weighted (c F : PTm 2) (k w x m B : PTm n) (hj : Γ ⊢[PRAAx] lt j f) :
    let N := pw m f*B
    Γ ⊢[PRAAx] matEq (tensorSlot (weighted c F k w x m) m f B j)
      (weighted c (slotFamily F) k w (slotData x m f B j) N) N N := by
  unfold weighted
  refine tensorSlot_sum_of_terms hj ?_
  dsimp only [slotTerms]
  ipra_enter [_hi] with [hj] using [subst_matEq,subst_tensorSlot,subst_inst2,subst_slotData,
    subst_data,subst_ap2]
  exact ipra_chain matEq_trans [
    tensorSlot_congr _ hj (matEq_of_eq (weighted_at c F _ _ _ _)),
    tensorSlot_scale _ _ _ _ hj,
    scaleMat_congr_matEq (rationalEq_refl _) (matEq_of_eq (slotFamily_at F _ _ _ _ _ _).eqSymm),
    matEq_of_eq (weighted_at c (slotFamily F) _ _ _ _).eqSymm]

theorem tensorSlot_weighted_mul (c F : PTm 2) (k w x U m B : PTm n) (hj : Γ ⊢[PRAAx] lt j f) :
    let N := pw m f*B
    Γ ⊢[PRAAx] matEq (tensorSlot (matMul (weighted c F k w x m) U m m m) m f B j)
      (matMul (weighted c (slotFamily F) k w (slotData x m f B j) N)
        (tensorSlot U m f B j) N N N) N N := by
  have eq := matEq_refl (Γ := Γ) (matMul (weighted c F k w x m) U m m m) m m
  exact matEq_trans (matEq_symm (tensorSlot_mul B hj eq))
    (matMul_congr_left _ _ _ _ (tensorSlot_weighted c F k w x m B hj))

#print axioms tensorSlot_congr
#print axioms tensorSlot_add
#print axioms tensorSlot_scale
#print axioms tensorSlot_sum_of_terms
#print axioms slotFamily_at
#print axioms tensorSlot_sum
#print axioms tensorSlot_weighted
#print axioms tensorSlot_weighted_mul

end LeanProofs.IPRA.Analysis.RationalTensorPower
