import IPRADerivations.Combinatorics.WeightedTests.SpreadSchurScalar
import IPRADerivations.Foundations.BoundedInductTactic

/-! # Scalar Schur estimate for finite sums with two families of weights -/

set_option autoImplicit false
set_option maxHeartbeats 450000

namespace LeanProofs.IPRA.Combinatorics.WeightedTests.Fibers.Schur

open_ipra

variable {n : ℕ} {Γ : List (Fm PTm n)}
variable {A F G : PTm 2} {N x y z D R : PTm n}

def majorant (A F G : PTm 2) (N x y z D R : PTm n) :=
  Fm.all (lt (var 0) (Syn.shift N) ⟶
    le (Syn.shift D*pw (inst2 A (var 0) (Syn.shift x)) two)
      (inst2 F (var 0) (Syn.shift y)*inst2 G (var 0) (Syn.shift z)*Syn.shift R))

ipra_subst majorant [Syn.subst_shift, Syn.shift_subst]

theorem majorant_sum (h : Γ ⊢[PRAAx] majorant A F G N x y z D R) :
    Γ ⊢[PRAAx] le (D*pw (ap2 (sumF A) N x) two)
      (ap2 (sumF F) N y*ap2 (sumF G) N z*R) := by
  ipra_binduct_upto N
  · ipra_rw* [sum_zero, Common.pw_two]
    ipra_le!
  · ipra_step [ih,hi]
    ipra_rw [sum_succ' A, sum_succ' F, sum_succ' G]
    exact majorant_add ih (h.allOpen.wk2.impE hi)

#print axioms majorant_sum

end LeanProofs.IPRA.Combinatorics.WeightedTests.Fibers.Schur
