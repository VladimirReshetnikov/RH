import IPRADerivations.Analysis.LinearAlgebra.Local.RationalMaskMaps
import IPRADerivations.Foundations.FiniteSetExponential

/-! # Recovering a matching row from a retained class block

A hit provides a word below the block width, so quotient and
remainder can be used without any separate positivity hypothesis. -/

set_option autoImplicit false
set_option maxRecDepth 12000
set_option maxHeartbeats 1600000

namespace LeanProofs.IPRA.Analysis.RationalIntegralRepresentation.ClassMask

open_ipra
open LeanProofs.IPRA.Foundations
open FilteredEnumeration (rank)
open FilteredEnumerationCode (subst_sel)
open FiniteSetExponential (fst_lt pair_eta)

variable {Γ : List (Fm PTm 1)} {u : ClassMask} {v t a k r z : PTm 1}

theorem reverse (ord : Γ ⊢[PRAAx] orderData u.E u.e u.d u.D)
    (ht : Γ ⊢[PRAAx] le t v)
    (hz : Γ ⊢[PRAAx] lt z (u.count * wordLimit u.e u.d u.D t))
    (hit : Γ ⊢[PRAAx] inst2 (u.cells t) z (var 0) ≐ one) :
    let r := inst2 (u.restore v t) z (var 0)
    Γ ⊢[PRAAx] lt r (rowTotal u.E u.e u.d u.D v v) ⋏
      (inst2 (u.test v t) r (var 0) ≐ one) ⋏ (inst2 (u.project v t) r (var 0) ≐ z) := by
  rw [cells_at] at hit
  have bounds := (classRow_bounds ord hit).andE₂
  have pos := Common.pos_of_one_le (lt_of_le_of_lt (zero_le _) bounds.andE₁)
  ipra_rcases address_spec (u := u) (fst_lt pos hz) as ⟨_,matchLabel,recover⟩
  have small := bounds.andE₂.andE₂
  ipra_rcases class_resize ord hit (le_trans small ht) as ⟨row,size,undo⟩
  ipra_rcases row_index_at ord row as ⟨hr,sz,addr,word⟩
  rw [restore_at]
  refine .andI hr (.andI ((test_iff _ _ _ _).iffMpr (.andI ?_ ?_)) ?_)
  · ipra_rw [addr] using [subst_inst2]
    exact matchLabel
  · exact le_congr (sz.eqTrans size).eqSymm (.eqRefl _) small
  · rw [project_at]
    unfold position
    ipra_rw [addr,word] using [rank,subst_resizeWord,subst_classBasis]
    exact (congrAdd (congrMul recover (.eqRefl _)) undo).eqTrans (pair_eta pos z).eqSymm

#print axioms reverse

end LeanProofs.IPRA.Analysis.RationalIntegralRepresentation.ClassMask
