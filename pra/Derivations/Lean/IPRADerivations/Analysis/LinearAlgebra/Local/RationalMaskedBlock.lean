import IPRADerivations.Analysis.LinearAlgebra.Local.RationalMaskedRows
import IPRADerivations.Analysis.LinearAlgebra.Local.RationalFlatBlock
import IPRADerivations.Analysis.Inequalities.NonnegativeArithmetic.LatticeCountComparison
import IPRADerivations.Foundations.GeneratedModels.SumEquality

/-! # One block for each retained class

Dividing a cell position by the word limit recovers the position
in the filtered list. The remainder is the word in that class. -/

set_option autoImplicit false
set_option maxRecDepth 12000

namespace LeanProofs.IPRA.Analysis.RationalIntegralRepresentation.ClassMask

open_ipra
open LeanProofs.IPRA.Foundations
open GeneratedModels (theory sum_eq_model)
open ModelCompleteness (PRAModel)

variable {M : PRAModel} {x : M.V}

theorem block_at (u : ClassMask) (t k : PTm 1) :
    (inst2 (BlockSum.blkB (u.cells t)) k (pairT (wordLimit u.e u.d u.D t) (var 0)) ≐
      inst2 flatBlock (u.address k) (flatBlockData u.E u.e u.d u.D t)) ∈ theory M x := by
  have rows := sum_eq_model (M := M) (x := x) (offB (u.cells t)) flatCell
    (wordLimit u.e u.d u.D t) (pairT (k * wordLimit u.e u.d u.D t) (var 0)) (flatCellData u.E u.e u.d u.D t (u.address k)) (by
      intro j hj
      ipra_derive [hj]
      refine (inst2_offB_pair (u.cells t) j (k * wordLimit u.e u.d u.D t) (var 0)).eqTrans
        (.eqTrans ?_ (flatCell_at u.E (u.address k) hj).eqSymm)
      rw [cells_at]
      have hw := Common.pos_of_one_le (lt_of_le_of_lt (zero_le j) hj)
      ipra_rcases BlockSum.qr_block (i := k) hw hj as ⟨pos,word⟩
      have addr := FilteredEnumerationCode.sel_congr u.keep pos
        (.eqRefl (classLimit u.d u.D)) (.eqRefl (var 0))
      unfold address
      ipra_rw [addr,word] using [subst_classRow])
  ipra_derive [rows]
  exact (BlockSum.blk_at (u.cells t) k (wordLimit u.e u.d u.D t) (var 0)).eqTrans
    (rows.eqTrans (flatBlock_at u.E u.e u.d u.D t (u.address k)).eqSymm)

theorem partition (u : ClassMask) {t V h : PTm 1}
    (total : (V ≐ ap2 (sumF (u.cells t)) (u.count * wordLimit u.e u.d u.D t) (var 0)) ∈ theory M x)
    (size : (h ≐ u.count) ∈ theory M x) :
    LatticeCount.partition M x h V (fun w =>
      ∃ i, (classBit u.E u.e u.d u.D i ≐ one) ∈ theory M x ∧
        (w ≐ inst2 flatBlock i (flatBlockData u.E u.e u.d u.D t)) ∈ theory M x) := by
  let W := wordLimit u.e u.d u.D t
  refine ⟨BlockSum.blkB (u.cells t),pairT W (var 0),?_,?_⟩
  · ipra_derive [total,size]
    exact total.eqTrans ((BlockSum.block_sum (u.cells t) u.count W (var 0)).eqTrans
      (congrAp2 _ size.eqSymm (.eqRefl _)))
  · intro k hk
    refine ⟨u.address k,?_,u.block_at t k⟩
    ipra_derive [size,hk]
    exact (address_spec (u := u) (lt_congr (.eqRefl k) size hk)).andE₁

#print axioms block_at
#print axioms partition

end LeanProofs.IPRA.Analysis.RationalIntegralRepresentation.ClassMask
