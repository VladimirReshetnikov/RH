import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalMatrixSumCanonical
import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalOutputGroups

/-! # Removing a family which cancels at a fixed output and label

The partition can depend on both the output and the summand. Only
the grouped sum of the removed family is required to vanish. -/

set_option autoImplicit false
set_option maxHeartbeats 750000

namespace LeanProofs.IPRA.Analysis.RationalMatrixFamilies

open_ipra
open RationalBlockTriangular
open RationalMatrixAlgebra
open RationalGreedySubspaceSelection (matSum)
open GaussianRationalFubini (row_entry)

variable {n : ℕ} {Γ : List (Fm PTm n)}
variable {U V W tag : PTm 2} {N s z x j i k : PTm n}

theorem kept_hit (X : PTm 2) (s x : PTm n) (h : Γ ⊢[PRAAx] inst2 tag k z ≐ j) :
    Γ ⊢[PRAAx] inst2 (kept tag X) k (arguments j s z x) ≐ inst2 X k x :=
  (row_entry (masked tag X) j k (pairT s (pairT z x))).eqTrans (masked_hit X s x h)

theorem kept_miss (X : PTm 2) (s x : PTm n) (h : Γ ⊢[PRAAx] neg (inst2 tag k z ≐ j)) :
    Γ ⊢[PRAAx] inst2 (kept tag X) k (arguments j s z x) ≐ zeroMat s s :=
  (row_entry (masked tag X) j k (pairT s (pairT z x))).eqTrans (masked_miss X s x h)

theorem split_kept (tag : PTm 2) (j z : PTm n) (part : Γ ⊢[PRAAx] splits U V W N x x x s) :
    let d := arguments j s z x
    Γ ⊢[PRAAx] splits (kept tag U) (kept tag V) (kept tag W) N d d d s := by
  dsimp only [splits]
  ipra_enter [hk] with [part] using [subst_splits,subst_matEq,subst_matAdd,subst_arguments,subst_inst2]
  ipra_scope k sh _
  have row := splits_at part hk
  ipra_rcases eq_or_ne (inst2 tag k (sh z)) (sh j) as hit | miss with [row]
  · exact matEq_trans (matEq_of_eq (kept_hit U _ _ hit)) (matEq_trans row
      (matEq_symm (matAdd_congr_matEq (matEq_of_eq (kept_hit V _ _ hit))
        (matEq_of_eq (kept_hit W _ _ hit)))))
  exact matEq_trans (matEq_of_eq (kept_miss U _ _ miss)) (matEq_symm (matEq_trans
    (matAdd_congr_matEq (matEq_of_eq (kept_miss V _ _ miss)) (matEq_of_eq (kept_miss W _ _ miss)))
    (matAdd_zero_left _ _ _)))

theorem grouped_cancellation (part : Γ ⊢[PRAAx] splits U V W N x x x s)
    (cancel : Γ ⊢[PRAAx] matEq (inst2 (grouped tag W) j (groups N s z x)) (zeroMat s s) s s) :
    Γ ⊢[PRAAx] inst2 (grouped tag U) j (groups N s z x) ≐
      inst2 (grouped tag V) j (groups N s z x) := by
  have nil := matEq_trans (matEq_of_eq (grouped_at tag W j N s z x).eqSymm) cancel
  exact (grouped_at tag U j N s z x).eqTrans
    ((sum_code_of_cancellation (split_kept tag j z part) nil).eqTrans (grouped_at tag V j N s z x).eqSymm)

theorem output_cancellation (part : Γ ⊢[PRAAx] splits U V W N (pairT i x) (pairT i x) (pairT i x) s)
    (cancel : Γ ⊢[PRAAx] matEq (inst2 (byOutput tag W) j (pairT i (groupData N s z x)))
      (zeroMat s s) s s) :
    let d := pairT i (groupData N s z x)
    Γ ⊢[PRAAx] inst2 (byOutput tag U) j d ≐ inst2 (byOutput tag V) j d := by
  have nil := matEq_trans (matEq_of_eq (byOutput_at tag W j i N s z x).eqSymm) cancel
  exact (byOutput_at tag U j i N s z x).eqTrans
    ((grouped_cancellation part nil).eqTrans (byOutput_at tag V j i N s z x).eqSymm)

#print axioms split_kept
#print axioms grouped_cancellation
#print axioms output_cancellation

end LeanProofs.IPRA.Analysis.RationalMatrixFamilies
