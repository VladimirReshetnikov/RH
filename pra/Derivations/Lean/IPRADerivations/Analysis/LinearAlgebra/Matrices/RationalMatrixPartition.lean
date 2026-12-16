import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalMaskedMatrix
import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalMatrixFubini
import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalMatrixSumSplit
import IPRADerivations.Combinatorics.WeightedTests.SpreadMassFibers

/-! # Group a matrix sum by labels and recover its complement

The piece at label zero is retained in the full sum. At any
nonzero label the complementary family omits exactly that piece. -/

set_option autoImplicit false
set_option maxHeartbeats 450000
set_option maxRecDepth 8600

namespace LeanProofs.IPRA.Analysis.RationalMatrixFamilies

open_ipra
open RationalMatrixAlgebra
open RationalBlockTriangular
open RationalGreedySubspaceSelection (matSum)
open RationalMatrixTraceAndProjectors (matSub matSub_congr_matEq)
open GaussianRationalFubini (row_entry)
open LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadMassFibers (covers)

variable {n : ℕ} {Γ : List (Fm PTm n)}
variable {tag X : PTm 2} {N K s z x j : PTm n}

def grouped (tag X : PTm 2) := rowTotals (masked tag X)

def groups (N s z x : PTm n) := pairT N (pairT s (pairT s (pairT z x)))

def arguments (j s z x : PTm n) := pairT j (pairT s (pairT z x))

ipra_subst groups
ipra_subst arguments

theorem grouped_at (tag X : PTm 2) (j N s z x : PTm n) :
    Γ ⊢[PRAAx] inst2 (grouped tag X) j (groups N s z x) ≐
      matSum (GaussianRationalFubini.rowBody (masked tag X)) N (arguments j s z x) s :=
  rowTotals_at _ _ _ _ _

theorem partition_sum (X : PTm 2) (s x : PTm n) (h : Γ ⊢[PRAAx] covers tag N K z) :
    Γ ⊢[PRAAx] matEq (matSum (grouped tag X) K (groups N s z x) s) (matSum X N x s) s s := by
  refine matEq_trans (matrix_fubini (masked tag X) K N s (pairT s (pairT z x))) ?_
  apply sum_agrees
  unfold agrees
  ipra_enter [hi] using [subst_matEq,subst_inst2,subst_pairT]
  refine matEq_trans (matEq_of_eq (columnTotals_at _ _ _ _ _)) ?_
  exact masked_column X _ _ (h.allOpen.wk.impE hi)

def others (tag X : PTm 2) : PTm 2 :=
  let j := fstT (var 1)
  let d := sndT (var 1)
  let s := fstT d
  let zx := sndT d
  let A := inst2 X (var 0) (sndT zx)
  condVal (eqb j zero) A
    (condVal (eqb (inst2 tag (var 0) (fstT zx)) j) (zeroMat s s) A)

theorem others_at (tag X : PTm 2) (i j s z x : PTm n) :
    Γ ⊢[PRAAx] inst2 (others tag X) i (arguments j s z x) ≐
      condVal (eqb j zero) (inst2 X i x)
        (condVal (eqb (inst2 tag i z) j) (zeroMat s s) (inst2 X i x)) := by
  change Γ ⊢[PRAAx] Syn.subst ![i,arguments j s z x] (others tag X) ≐ _
  simp only [others,subst_condVal,subst_eqb,subst_inst2,subst_zeroMat,subst_fstT,subst_sndT,
    Syn.subst_var,Matrix.cons_val_zero,Matrix.cons_val_one,PTm.subst_zero]
  ipra_pair_simp using [arguments,subst_condVal,subst_eqb,subst_inst2,subst_zeroMat]

theorem all_others (tag X : PTm 2) (N s z x : PTm n) (e : Γ ⊢[PRAAx] j ≐ zero) :
    Γ ⊢[PRAAx] matEq (matSum X N x s) (matSum (others tag X) N (arguments j s z x) s) s s := by
  apply sum_agrees
  unfold agrees
  ipra_enter [_hi] with [e] using [subst_matEq,subst_inst2,subst_arguments]
  exact matEq_of_eq ((others_at _ _ _ _ _ _ _).eqTrans (condVal_one (eqb_of_eq e))).eqSymm

private theorem split_at (tag X : PTm 2) (i s z x : PTm n) (ne : Γ ⊢[PRAAx] neg (j ≐ zero)) :
    Γ ⊢[PRAAx] matEq (inst2 X i x) (matAdd (inst2 (others tag X) i (arguments j s z x))
      (inst2 (GaussianRationalFubini.rowBody (masked tag X)) i (arguments j s z x)) s s) s s := by
  have other := (others_at tag X i j s z x).eqTrans (condVal_zero (eqb_of_ne ne))
  have row := row_entry (Γ := Γ) (masked tag X) j i (pairT s (pairT z x))
  apply matEq_symm
  ipra_rcases eq_or_ne (inst2 tag i z) j as hit | miss with [other,row]
  · exact matEq_trans (matAdd_congr_matEq
      (matEq_of_eq (other.eqTrans (condVal_one (eqb_of_eq hit))))
      (matEq_of_eq (row.eqTrans (masked_hit X s x hit)))) (matAdd_zero_left _ _ _)
  exact matEq_trans (matAdd_congr_matEq
    (matEq_of_eq (other.eqTrans (condVal_zero (eqb_of_ne miss))))
    (matEq_of_eq (row.eqTrans (masked_miss X s x miss)))) (matAdd_zero_right _ _ _)

theorem rest_others (tag X : PTm 2) (N s z x : PTm n) (ne : Γ ⊢[PRAAx] neg (j ≐ zero)) :
    Γ ⊢[PRAAx] matEq (matSub (matSum X N x s) (inst2 (grouped tag X) j (groups N s z x)) s s)
      (matSum (others tag X) N (arguments j s z x) s) s s := by
  refine matEq_trans (matSub_congr_matEq (matEq_refl (matSum X N x s) s s) (matEq_of_eq (grouped_at tag X j N s z x))) ?_
  refine sum_complement (U := X) (V := others tag X)
    (W := GaussianRationalFubini.rowBody (masked tag X)) (x := x)
    (y := arguments j s z x) (z := arguments j s z x) ?_
  unfold splits
  ipra_enter [_hi] with [ne] using [subst_matEq,subst_matAdd,subst_inst2,subst_arguments]
  simpa only [Syn.shift,GaussianRationalFubini.row_body_at] using
    split_at tag X (var 0) (Syn.shift s) (Syn.shift z) (Syn.shift x) ne

#print axioms partition_sum
#print axioms all_others
#print axioms rest_others

end LeanProofs.IPRA.Analysis.RationalMatrixFamilies
