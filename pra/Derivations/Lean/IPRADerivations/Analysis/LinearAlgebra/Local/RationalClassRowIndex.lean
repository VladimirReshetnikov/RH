import IPRADerivations.Analysis.LinearAlgebra.Local.RationalClassRowSearch

/-! # Consecutive indices for occupied class rows

Select a retained position to read the numerical size and both
coordinates. In the other direction rank the unique position determined
by a class and a word. The size is computed before compression. -/

set_option autoImplicit false
set_option maxRecDepth 12000

namespace LeanProofs.IPRA.Analysis.RationalIntegralRepresentation

open_ipra
open LeanProofs.IPRA.Foundations
open FilteredEnumeration (rank rank_lt_size sel_rank)

variable {n : ℕ} {Γ : List (Fm PTm n)} {E e d D v t z r s i k : PTm n}

def indexSize (E e d D v r : PTm n) := rawSize e d D v (rowSelect E e d D v r)
def indexClass (E e d D v r : PTm n) := rawClass e d D v (rowSelect E e d D v r)
def indexWord (E e d D v r : PTm n) := rawWord e d D v (rowSelect E e d D v r)
def rowIndex (E e d D v i k : PTm n) := rowRank E e d D v (rowPosition E e d D v i k)

ipra_subst indexSize [subst_rawSize,subst_rowSelect]
ipra_subst indexClass [subst_rawClass,subst_rowSelect]
ipra_subst indexWord [subst_rawWord,subst_rowSelect]
ipra_subst rowIndex [subst_rowRank,subst_rowPosition]

theorem index_entry (hr : Γ ⊢[PRAAx] lt r (rowTotal E e d D v v)) :
    let i := indexClass E e d D v r
    let k := indexWord E e d D v r
    Γ ⊢[PRAAx] (classRow E e d D v i k ≐ one) ⋏
      (indexSize E e d D v r ≐ classSize E e d D v i k) ⋏ (rowIndex E e d D v i k ≐ r) := by
  intro i k
  ipra_rcases row_select hr as ⟨_,on,eq⟩
  ipra_rcases raw_entry on as ⟨h,size,pos⟩
  refine .andI h (.andI size ?_)
  unfold rowIndex i k indexClass indexWord
  ipra_rw [pos] using [subst_rowRank]
  exact eq

theorem row_index_at {Δ : List (Fm PTm 1)} {E e d D v i k : PTm 1}
    (ord : Δ ⊢[PRAAx] orderData E e d D)
    (h : Δ ⊢[PRAAx] classRow E e d D v i k ≐ one) :
    let r := rowIndex E e d D v i k
    Δ ⊢[PRAAx] lt r (rowTotal E e d D v v) ⋏ (indexSize E e d D v r ≐ classSize E e d D v i k) ⋏
      (indexClass E e d D v r ≐ i) ⋏ (indexWord E e d D v r ≐ k) := by
  intro r
  ipra_rcases row_position ord h as ⟨bound,size,addr,word⟩
  have kept := (row_kept _ _ _ _ _ _).iffMpr (raw_position ord h)
  have back : Δ ⊢[PRAAx] rowSelect E e d D v r ≐ rowPosition E e d D v i k :=
    sel_rank rowProgram bound kept
  refine .andI (rank_lt_size rowProgram bound kept) ?_
  unfold indexSize indexClass indexWord
  ipra_rw [back] using [subst_rawSize,subst_rawClass,subst_rawWord]
  exact ipra_and [size,addr,word]

#print axioms subst_indexSize
#print axioms subst_indexClass
#print axioms subst_indexWord
#print axioms subst_rowIndex
#print axioms index_entry
#print axioms row_index_at

end LeanProofs.IPRA.Analysis.RationalIntegralRepresentation
