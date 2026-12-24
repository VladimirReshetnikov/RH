import IPRADerivations.Analysis.LinearAlgebra.Local.RationalFlatCount
import IPRADerivations.Core.BlockSum

/-! # Splitting the flat count by class

Each block uses the common word limit. At an in-range word its summand
is the class row bit, which already checks the class-specific bound. -/

set_option autoImplicit false
set_option maxRecDepth 12000

namespace LeanProofs.IPRA.Analysis.RationalIntegralRepresentation

open_ipra
open LeanProofs.IPRA.Foundations
open BoundedReflection (sgB inst2_sgB)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def flatBlock := BlockSum.blkB (sgB flatProgram)
def flatCell := offB (sgB flatProgram)

def flatBlockData (E e d D v : PTm n) :=
  pairT (wordLimit e d D v) (rowParams E e d D v)

def flatCellData (E e d D v i : PTm n) :=
  pairT (i * wordLimit e d D v) (rowParams E e d D v)

ipra_subst flatBlockData [subst_pairT,subst_wordLimit,subst_rowParams]
ipra_subst flatCellData [subst_pairT,subst_wordLimit,subst_rowParams]

theorem flatTotal_blocks (E e d D v : PTm n) :
    Γ ⊢[PRAAx] flatTotal E e d D v ≐
      ap2 (sumF flatBlock) (classLimit d D) (flatBlockData E e d D v) :=
  BlockSum.block_sum (sgB flatProgram) (classLimit d D) (wordLimit e d D v) (rowParams E e d D v)

theorem flatBlock_at (E e d D v i : PTm n) :
    Γ ⊢[PRAAx] inst2 flatBlock i (flatBlockData E e d D v) ≐
      ap2 (sumF flatCell) (wordLimit e d D v) (flatCellData E e d D v i) :=
  BlockSum.blk_at (sgB flatProgram) i (wordLimit e d D v) (rowParams E e d D v)

theorem flatCell_at {e d D v k : PTm n} (E i : PTm n)
    (hk : Γ ⊢[PRAAx] lt k (wordLimit e d D v)) :
    Γ ⊢[PRAAx] inst2 flatCell k (flatCellData E e d D v i) ≐ classRow E e d D v i k := by
  let W := wordLimit e d D v
  have atWord : Γ ⊢[PRAAx] inst2 flatProgram (i*W+k) (rowParams E e d D v) ≐
      classRow E e d D v i k := by
    refine (flatProgram_at E e d D v (i*W+k)).eqTrans ?_
    have hw := Common.pos_of_one_le (lt_of_le_of_lt (zero_le k) hk)
    ipra_rcases BlockSum.qr_block (i := i) hw hk as ⟨hi,hword⟩
    dsimp only [flatBit,W]
    ipra_rw [hi,hword] using [subst_classRow]
  have step := inst2_offB_pair (Γ := Γ) (sgB flatProgram) k (i*W) (rowParams E e d D v)
  rw [inst2_sgB] at step
  refine step.eqTrans ((Common.congrSg atWord).eqTrans ?_)
  ipra_rcases classRow_cases E e d D v i k as off | on
  · exact (BoundedFormulas.sg_of_zero off).eqTrans off.eqSymm
  · exact (BoundedFormulas.sg_of_pos (c := zero) on).eqTrans on.eqSymm

#print axioms subst_flatBlockData
#print axioms subst_flatCellData
#print axioms flatTotal_blocks
#print axioms flatBlock_at
#print axioms flatCell_at

end LeanProofs.IPRA.Analysis.RationalIntegralRepresentation
