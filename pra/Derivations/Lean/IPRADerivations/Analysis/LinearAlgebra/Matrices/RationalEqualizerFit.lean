import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalPowerFit
import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalNaturalScaling

/-! # Polynomial actions on an equalizer

Every matrix represented by a column of E commutes with A when the
left and right actions of A agree on E. This property is closed under
products and linear combinations, so it passes to a fit on powers of A.
No projection or metric condition on E is required. -/

set_option autoImplicit false
set_option maxHeartbeats 900000
set_option maxRecDepth 19000

namespace LeanProofs.IPRA.Analysis.RationalEqualizerTrace

open_ipra
open GaussianRationalRowIndependence (transpose)
open GaussianRationalSyntheticBounds (natCode)
open RationalBlockTriangular (matAdd matAdd_congr_matEq zeroMat)
open RationalCyclicAction (power subst_power power_zero power_succ)
open RationalDivision (rationalEq_refl)
open RationalGreedySubspaceSelection (matSum_zero matSum_succ subst_matSum)
open RationalKroneckerProduct (matKron_congr_matEq matMul_matKron matKron_add_left
  matKron_add_right matKron_scale_left matKron_scale_right)
open RationalMatrixAlgebra
open RationalMatrixAverages (weighted weighted_at subst_data)
open RationalMatrixDistributivity (matMul_add_left transpose_matAdd)
open RationalMatrixScaling (scaleMat scaleMat_mul_right scaleMat_congr_matEq)
open RationalMatrixTraceAndProjectors (transpose_scaleMat)
open RationalMatrixTranspose (transpose_congr_matEq transpose_identityMat transpose_matMul)
open RationalNaturalScaling (scale_zero)
open RationalPowerFit (fit powers powers_at)

variable {n : ℕ} {Γ : List (Fm PTm n)} {A B E m N x : PTm n} {F : PTm 2}

theorem left_mul_left (A B m : PTm n) :
    let d := m*m
    Γ ⊢[PRAAx] matEq (matMul (left A m) (left B m) d d d) (left (matMul A B m m m) m) d d :=
  matEq_trans (matMul_matKron A (identityMat m) B (identityMat m) m m m m m m)
    (matKron_congr_matEq (matEq_refl _ _ _) (matMul_id_left _ _ _))

/-- Composition of right actions reverses the order of the matrices. -/
theorem right_mul_right (A B m : PTm n) :
    let d := m*m
    Γ ⊢[PRAAx] matEq (matMul (right A m) (right B m) d d d) (right (matMul B A m m m) m) d d :=
  matEq_trans (matMul_matKron (identityMat m) (transpose A m m)
    (identityMat m) (transpose B m m) m m m m m m)
    (matKron_congr_matEq (matMul_id_left _ _ _) (matEq_symm (transpose_matMul B A m m m)))

theorem right_mul_left (A B m : PTm n) :
    let d := m*m
    Γ ⊢[PRAAx] matEq (matMul (right A m) (left B m) d d d) (pair B A m) d d :=
  matEq_trans (matMul_matKron (identityMat m) (transpose A m m) B (identityMat m) m m m m m m)
    (matKron_congr_matEq (matMul_id_left _ _ _) (matMul_id_right _ _ _))

theorem left_right_commute (A B m : PTm n) :
    let d := m*m
    Γ ⊢[PRAAx] matEq (matMul (left A m) (right B m) d d d)
      (matMul (right B m) (left A m) d d d) d d :=
  matEq_trans (left_mul_right A B m) (matEq_symm (right_mul_left B A m))

private theorem agrees_of_actions {L R : PTm n}
    (l : Γ ⊢[PRAAx] matEq (left A m) L (m*m) (m*m))
    (r : Γ ⊢[PRAAx] matEq (right A m) R (m*m) (m*m))
    (e : Γ ⊢[PRAAx] matEq (matMul L E (m*m) (m*m) (m*m))
      (matMul R E (m*m) (m*m) (m*m)) (m*m) (m*m)) :
    Γ ⊢[PRAAx] agrees A E m :=
  ipra_chain matEq_trans [matMul_congr_left E _ _ _ l, e, matEq_symm (matMul_congr_left E _ _ _ r)]

theorem agrees_congr (eq : Γ ⊢[PRAAx] matEq A B m m) (h : Γ ⊢[PRAAx] agrees B E m) :
    Γ ⊢[PRAAx] agrees A E m :=
  agrees_of_actions (matKron_congr_matEq eq (matEq_refl (identityMat m) m m))
    (matKron_congr_matEq (matEq_refl (identityMat m) m m) (transpose_congr_matEq eq)) h

theorem agrees_id (E m : PTm n) : Γ ⊢[PRAAx] agrees (identityMat m) E m :=
  matMul_congr_left E (m*m) (m*m) (m*m) (matKron_congr_matEq
    (matEq_refl (identityMat m) m m) (matEq_symm (transpose_identityMat m)))

theorem agrees_mul (ha : Γ ⊢[PRAAx] agrees A E m) (hb : Γ ⊢[PRAAx] agrees B E m) :
    Γ ⊢[PRAAx] agrees (matMul A B m m m) E m := by
  refine agrees_of_actions (matEq_symm (left_mul_left A B m))
    (matEq_symm (right_mul_right B A m)) ?_
  dsimp only [agrees] at ha hb
  ipra_mat_mul [hb, left_right_commute A B m, ha]

theorem agrees_power (i : PTm n) (h : Γ ⊢[PRAAx] agrees A E m) :
    Γ ⊢[PRAAx] agrees (power A m i) E m := by
  ipra_binduct i using [subst_agrees, subst_power]
  · ipra_rw [power_zero] using [subst_agrees]
    exact agrees_id _ _
  · ipra_step [ih] with [h] using [subst_agrees, subst_power]
    ipra_rw [power_succ] using [subst_agrees]
    exact agrees_mul h ih

theorem agrees_add (ha : Γ ⊢[PRAAx] agrees A E m) (hb : Γ ⊢[PRAAx] agrees B E m) :
    Γ ⊢[PRAAx] agrees (matAdd A B m m) E m := by
  refine agrees_of_actions (matKron_add_left A B (identityMat m) m m m m)
    (matEq_trans (matKron_congr_matEq (matEq_refl (identityMat m) m m) (transpose_matAdd A B m m))
      (matKron_add_right _ _ _ _ _ _ _)) ?_
  exact ipra_chain matEq_trans [matMul_add_left _ _ _ _ _ _, matAdd_congr_matEq ha hb,
    matEq_symm (matMul_add_left _ _ _ _ _ _)]

theorem agrees_scale (s : PTm n) (h : Γ ⊢[PRAAx] agrees A E m) :
    Γ ⊢[PRAAx] agrees (scaleMat s A m m) E m := by
  refine agrees_of_actions (matKron_scale_left s A (identityMat m) m m m m)
    (matEq_trans (matKron_congr_matEq (matEq_refl (identityMat m) m m) (transpose_scaleMat s A m m))
      (matKron_scale_right _ _ _ _ _ _ _)) ?_
  exact ipra_chain matEq_trans [scaleMat_mul_right _ _ _ _ _ _,
    scaleMat_congr_matEq (rationalEq_refl s) h, matEq_symm (scaleMat_mul_right _ _ _ _ _ _)]

theorem agrees_zero (E m : PTm n) : Γ ⊢[PRAAx] agrees (zeroMat m m) E m :=
  agrees_congr (matEq_symm (scale_zero (identityMat m) m m))
    (agrees_scale (natCode zero) (agrees_id E m))

def agreesFamily (F : PTm 2) (E N m x : PTm n) :=
  Fm.all (lt (var 0) (Syn.shift N) ⟶
    agrees (inst2 F (var 0) (Syn.shift x)) (Syn.shift E) (Syn.shift m))

ipra_subst agreesFamily [Syn.shift_subst, Syn.subst_shift, subst_agrees, subst_inst2]

theorem agreesFamily_at {i : PTm n} (h : Γ ⊢[PRAAx] agreesFamily F E N m x)
    (hi : Γ ⊢[PRAAx] lt i N) :
    Γ ⊢[PRAAx] agrees (inst2 F i x) E m := by
  ipra_elim h at i with [hi] using [agreesFamily, subst_agrees, subst_inst2]

theorem agrees_weighted (c : PTm 2) (w : PTm n) (h : Γ ⊢[PRAAx] agreesFamily F E N m x) :
    Γ ⊢[PRAAx] agrees (weighted c F N w x m) E m := by
  unfold weighted
  ipra_binduct_upto N using [subst_agrees, subst_matSum, subst_data]
  · exact agrees_congr (matSum_zero _ _ _) (agrees_zero _ _)
  · ipra_step [ih,hi] with [h] using [subst_agreesFamily, subst_agrees, subst_matSum, subst_data]
    refine agrees_congr (matSum_succ _ _ _ _) (agrees_add ih ?_)
    ipra_rw [weighted_at] using [subst_agrees]
    exact agrees_scale _ (agreesFamily_at h hi)

theorem agrees_powers (pos : Bool) (N : PTm n) (h : Γ ⊢[PRAAx] agrees A E m) :
    Γ ⊢[PRAAx] agreesFamily (powers pos) E N m (pairT A m) := by
  unfold agreesFamily
  ipra_enter [_hi] with [h] using [subst_agrees, subst_inst2, subst_pairT]
  ipra_rw [powers_at] using [subst_agrees]
  exact agrees_power _ h

theorem agrees_fit (G X N : PTm n) (h : Γ ⊢[PRAAx] agrees A E m) :
    Γ ⊢[PRAAx] agrees (fit false G A X m N) E m :=
  agrees_weighted _ _ (agrees_powers false N h)

#print axioms left_right_commute
#print axioms agrees_mul
#print axioms agrees_power
#print axioms agrees_weighted
#print axioms agrees_fit

end LeanProofs.IPRA.Analysis.RationalEqualizerTrace
