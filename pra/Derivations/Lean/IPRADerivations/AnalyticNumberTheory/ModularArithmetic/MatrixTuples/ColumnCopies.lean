import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.MatrixTuples.PackedCopiesPrefix
import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.MatrixTuples.ColumnStable
import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.MatrixTuples.ColumnBlockCode

/-! # Stable prefixes of the tuple code of a direct sum -/

set_option autoImplicit false
set_option maxHeartbeats 530000

namespace LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic.ColumnFrames

open_ipra exports
open LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadSingular (column subst_column)
open PackedRectangle (copies copies_prefix subst_copies)

variable {n : ℕ} {Γ : List (Fm PTm n)} {p d b r j : PTm n}

def copiesMatrix (p d r B : PTm n) := matrix p (d*r) (copies p d r B)

ipra_subst copiesMatrix [subst_matrix,subst_copies]

theorem copies_column (B : PTm n) (hp : Γ ⊢[PRAAx] le two p) (hd : Γ ⊢[PRAAx] le one d)
    (hb : Γ ⊢[PRAAx] le b r) (hj : Γ ⊢[PRAAx] lt j (d*b)) :
    Γ ⊢[PRAAx] column p (d*r) (copiesMatrix p d r B) zero j ≐
      PackedRectangle.column p (d*b) (copies p d b B) j :=
  (matrix_at _ hp (lt_of_lt_of_le hj (mul_le_mul_left d hb))).eqTrans
    (copies_prefix B (le_trans Common.one_le_two hp) hd hb hj)

theorem copies_stable (B : PTm n) (hp : Γ ⊢[PRAAx] le two p) (hd : Γ ⊢[PRAAx] le one d)
    (hb : Γ ⊢[PRAAx] le b r) :
    Γ ⊢[PRAAx] stable p (d*r) (copiesMatrix p d r B) (d*b) := by
  unfold stable
  ipra_enter [hj] with [hp,hd,hb] using [subst_copiesMatrix,subst_column]
  exact lt_congr (copies_column _ hp hd hb hj).eqSymm (.eqRefl _)
    (PackedRectangle.column_lt _ _ _ (le_trans Common.one_le_two hp))

theorem copies_block_left (B T X : PTm n) (hp : Γ ⊢[PRAAx] le two p)
    (hd : Γ ⊢[PRAAx] le one d) (hb : Γ ⊢[PRAAx] le b r) (hj : Γ ⊢[PRAAx] lt j (d*b)) :
    Γ ⊢[PRAAx] PackedRectangle.column p (d*r)
      (blockCode p (d*r) (d*b) (copiesMatrix p d r B) T X) j ≐
      PackedRectangle.column p (d*b) (copies p d b B) j :=
  (matrix_at _ hp (lt_of_lt_of_le hj (mul_le_mul_left d hb))).eqSymm.eqTrans
    ((block_left _ _ _ hp (mul_le_mul_left d hb) hj).eqTrans (copies_column B hp hd hb hj))

#print axioms copies_stable
#print axioms copies_block_left

end LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic.ColumnFrames
