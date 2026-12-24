import IPRADerivations.Analysis.FiniteOperations.FiniteDifferences.AffineSumRecurrence
import IPRADerivations.Analysis.FiniteOperations.FiniteDifferences.InterlacedSigns

/-! # A single difference table for a signed sum of products

Keep the sample and parameter packed together as the last two
arguments of the signed sum program. Only the degree and the
number of terms have to read the underlying parameter. -/

set_option autoImplicit false

namespace LeanProofs.IPRA.Analysis.AffineDifference

open_ipra
open LeanProofs.IPRA.Foundations
open ModelCompleteness (PRAModel)
open RowVariation (entry differences)

def sumTable (A B C : ZT 2) (d R : PTm 1) : ZT 2 :=
  let y := sndT (var 1)
  (terms A B C).sum (inst1 R y) (pairT (inst1 d y) (pairT (var 0) (var 1)))

theorem sum_entry_at {n : ℕ} {Γ : List (Fm PTm n)} (A B C : ZT 2) (d R : PTm 1) (j i y : PTm n) :
    Γ ⊢[PRAAx] ZT.eq (entry (sumTable A B C d R) j (pairT i y))
      (total A B C (inst1 d y) (inst1 R y) j i y) := by
  change Γ ⊢[PRAAx] ZT.eq ((sumTable A B C d R).subst ![j,pairT i y]) _
  simp only [sumTable,ZB.subst_sum,subst_inst1,subst_pairT,subst_sndT,Syn.subst_var,
    Matrix.cons_val_zero,Matrix.cons_val_one]
  ipra_rw [snd_pair i y] using [ZB.subst_sum,subst_inst1,subst_total]
  exact .eqRefl _

theorem sum_entry {Γ : List (Fm PTm 1)} (A B C : ZT 2) (d R j i : PTm 1) :
    Γ ⊢[PRAAx] ZT.eq (entry (sumTable A B C d R) j (pairT i (var 0)))
      (total A B C d R j i (var 0)) := by
  simpa only [inst1_var] using sum_entry_at (Γ := Γ) A B C d R j i (var 0)

theorem sum_differences (M : PRAModel) (x : M.V) (A B C : ZT 2) (d R N : PTm 1) :
    differences M x (sumTable A B C d R) d N := by
  intro i _
  constructor
  · ipra_derive []
    ipra_zlc sum_entry A B C d R d i + total_constant A B C d R i (var 0) -
      sum_entry A B C d R d (succ i)
  · intro j hj
    ipra_derive [hj]
    ipra_zlc sum_entry A B C d R j (succ i) + total_step A B C d R j i (var 0) (le_of_lt hj) -
      sum_entry A B C d R j i - sum_entry A B C d R (succ j) i

#print axioms sum_entry_at
#print axioms sum_entry
#print axioms sum_differences

end LeanProofs.IPRA.Analysis.AffineDifference
