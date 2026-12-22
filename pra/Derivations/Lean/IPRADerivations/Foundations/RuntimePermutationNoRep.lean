import IPRADerivations.Foundations.RuntimePermutationWords
import IPRADerivations.Core.Pigeonhole

/-! Pairwise distinct entries have zero earlier occurrences in the
counting formulation of the pigeonhole principle. -/

set_option autoImplicit false

namespace LeanProofs.IPRA.Foundations.RuntimePermutationWords

open_ipra
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry)
open LeanProofs.IPRA.Pigeonhole (noRep inst2_E)

variable {n : ℕ} {Γ : List (Fm PTm n)}

private theorem read_entry (P i : PTm n) :
    inst2 (entry (var 1) (var 0)) i P = entry P i := by
  simp only [inst2,subst_entry,Syn.subst_var,Matrix.cons_val_zero,Matrix.cons_val_one]

theorem distinct_no_rep {P m : PTm n} (rows : Γ ⊢[PRAAx] distinct P m) :
    Γ ⊢[PRAAx] noRep (entry (var 1) (var 0)) m P := by
  unfold noRep
  ipra_enter [hi] with [rows] using [subst_distinct]
  rw [inst2_E,read_entry]
  refine MultiSums.sum2_zero_of_bounded _ ?_
  ipra_enter [hj] with [rows,hi] using [subst_distinct,subst_entry]
  rw [Permutation.inst3_mB,read_entry]
  exact eqb_of_ne (Order.ne_symm (distinct_at _ _ _ _ rows hi hj))

#print axioms distinct_no_rep

end LeanProofs.IPRA.Foundations.RuntimePermutationWords
