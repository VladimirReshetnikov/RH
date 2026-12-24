import IPRADerivations.Analysis.LinearAlgebra.Local.RationalClassRowCutoff
import IPRADerivations.Analysis.LinearAlgebra.Local.RationalClassRowRecovery

/-! # Transport between two tables of consecutive indices

Recompute the word in the new grid before taking the rank. Its rank
can change even though the class and size stay fixed. -/

set_option autoImplicit false
set_option maxRecDepth 12000

namespace LeanProofs.IPRA.Analysis.RationalIntegralRepresentation

open_ipra

def resizeIndex {n : ℕ} (E e d D v t r : PTm n) :=
  let i := indexClass E e d D v r
  rowIndex E e d D t i
    (resizeWord E e d D (classBasis d D i) v t (indexWord E e d D v r))

ipra_subst resizeIndex [subst_indexClass,subst_rowIndex,subst_resizeWord,
  subst_classBasis,subst_indexWord]

variable {Γ : List (Fm PTm 1)} {E e d D v t r : PTm 1}

theorem resize_index (ord : Γ ⊢[PRAAx] orderData E e d D)
    (hr : Γ ⊢[PRAAx] lt r (rowTotal E e d D v v))
    (small : Γ ⊢[PRAAx] le (indexSize E e d D v r) t) :
    let s := resizeIndex E e d D v t r
    Γ ⊢[PRAAx] lt s (rowTotal E e d D t t) ⋏
      (indexSize E e d D t s ≐ indexSize E e d D v r) ⋏
      (indexClass E e d D t s ≐ indexClass E e d D v r) ⋏
      (resizeIndex E e d D t v s ≐ r) := by
  intro s
  ipra_rcases index_entry hr as ⟨h,src,back⟩
  ipra_rcases class_resize ord h (le_congr src (.eqRefl t) small) as ⟨hit,size,undo⟩
  ipra_rcases row_index_at ord hit as ⟨hs,tgt,hi,hk⟩
  refine .andI hs (.andI (tgt.eqTrans (size.eqTrans src.eqSymm)) (.andI hi ?_))
  dsimp only [resizeIndex]
  ipra_rw [hi,hk,undo] using [subst_rowIndex,subst_resizeWord,subst_classBasis]
  exact back

#print axioms subst_resizeIndex
#print axioms resize_index

end LeanProofs.IPRA.Analysis.RationalIntegralRepresentation
