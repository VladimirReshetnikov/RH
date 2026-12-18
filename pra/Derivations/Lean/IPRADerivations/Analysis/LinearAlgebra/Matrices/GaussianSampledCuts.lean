import IPRADerivations.Analysis.LinearAlgebra.Matrices.GaussianSampledAverages
import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalSupportedDefect

/-! # Restricting a Gaussian family to a set of rows

Filtering commutes with realification. A discarded row has to be
replaced by a zero matrix in the appropriate coefficient system. -/

set_option autoImplicit false
set_option maxHeartbeats 850000
set_option maxRecDepth 24000

namespace LeanProofs.IPRA.Analysis.GaussianMatrixEnergy

open_ipra
open RationalBlockTriangular (zeroMat subst_zeroMat)
open RationalMatrixAlgebra
open RationalMatrixFamilies (kept arguments subst_arguments kept_hit kept_miss)
open RationalProjectedEnergy.Regular (gate cut cutData)
open RationalRealification (realify_zero)

variable {n : ℕ} {Γ : List (Fm PTm n)} {T V tag : PTm 2} {s i N t v z : PTm n}

def selectionData (s z t : PTm n) := pairT s (pairT z t)

ipra_subst selectionData []

def selected (tag T : PTm 2) : PTm 2 :=
  let s := fstT (var 1)
  let zt := sndT (var 1)
  condVal (eqb (inst2 tag (var 0) (fstT zt)) one) (inst2 T (var 0) (sndT zt))
    (assemble (zeroMat s s) (zeroMat s s) s s)

theorem selected_at (tag T : PTm 2) (i s z t : PTm n) :
    Γ ⊢[PRAAx] inst2 (selected tag T) i (selectionData s z t) ≐
      condVal (eqb (inst2 tag i z) one) (inst2 T i t)
        (assemble (zeroMat s s) (zeroMat s s) s s) := by
  change Γ ⊢[PRAAx] Syn.subst ![i,selectionData s z t] (selected tag T) ≐ _
  simp only [selected,subst_condVal,subst_eqb,subst_inst2,subst_assemble,subst_zeroMat,subst_sndT,
    subst_fstT,Syn.subst_var,Matrix.cons_val_zero,Matrix.cons_val_one,one,PTm.subst_zero,PTm.subst_succ]
  ipra_pair_simp using [selectionData,subst_condVal,subst_eqb,subst_inst2,subst_zeroMat,subst_assemble]

theorem selected_hit (T : PTm 2) (s t : PTm n) (hit : Γ ⊢[PRAAx] inst2 tag i z ≐ one) :
    Γ ⊢[PRAAx] inst2 (selected tag T) i (selectionData s z t) ≐ inst2 T i t :=
  (selected_at _ _ _ _ _ _).eqTrans (condVal_one (eqb_of_eq hit))

theorem selected_miss (T : PTm 2) (s t : PTm n) (miss : Γ ⊢[PRAAx] neg (inst2 tag i z ≐ one)) :
    Γ ⊢[PRAAx] inst2 (selected tag T) i (selectionData s z t) ≐
      assemble (zeroMat s s) (zeroMat s s) s s :=
  (selected_at _ _ _ _ _ _).eqTrans (condVal_zero (eqb_of_ne miss))

theorem realizes_kept (tag : PTm 2) (z : PTm n) (h : Γ ⊢[PRAAx] realizes V T s N v t) :
    Γ ⊢[PRAAx] realizes (kept tag V) (selected tag T) s N
      (arguments one (s*two) z v) (selectionData s z t) := by
  unfold realizes
  ipra_enter [hi] with [h] using [subst_matEq,subst_realified,subst_realizes,subst_inst2,
    subst_arguments,subst_selectionData]
  ipra_scope i sh _
  have e := realizes_at h hi
  ipra_rcases eq_or_ne (inst2 tag i (sh z)) one as hit | miss with [e]
  · ipra_rw [kept_hit V _ _ hit,selected_hit T _ _ hit] using [subst_matEq,subst_realified]
    exact e
  ipra_rw [kept_miss V _ _ miss,selected_miss T _ _ miss] using [subst_matEq,subst_realified]
  exact matEq_symm (matEq_trans (realified_of_parts (assemble_parts _ _ _ _)) (realify_zero _ _))

theorem realizes_cut (side : Bool) (test : PTm 2) (u z : PTm n)
    (h : Γ ⊢[PRAAx] realizes V T s N v t) :
    Γ ⊢[PRAAx] realizes (cut side test V) (selected (gate side test) T) s N
      (cutData (s*two) u z v) (selectionData s (pairT u z) t) :=
  realizes_kept (gate side test) (pairT u z) h

#print axioms realizes_kept
#print axioms realizes_cut

end LeanProofs.IPRA.Analysis.GaussianMatrixEnergy
