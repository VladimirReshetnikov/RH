import IPRADerivations.Combinatorics.WeightedTests.SpreadFixerSplit

/-! # Sum a cleared comparison on a selected part of a family -/

set_option autoImplicit false
set_option maxHeartbeats 850000

namespace LeanProofs.IPRA.Combinatorics.WeightedTests

open_ipra
open LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadResidueCount (restrict restrict_at total)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def comparison (X Y Z : PTm 2) (N x y z D F E a b c : PTm n) :=
  Fm.all (lt (var 0) (Syn.shift N) ⟶
    le (Syn.shift a*(Syn.shift F*Syn.shift E*inst2 X (var 0) (Syn.shift x)))
      (Syn.shift b*(Syn.shift D*Syn.shift E*inst2 Y (var 0) (Syn.shift y))+
       Syn.shift c*(Syn.shift D*Syn.shift F*inst2 Z (var 0) (Syn.shift z))))

ipra_subst comparison [Syn.shift_subst,Syn.subst_shift]

theorem compare_portions (f h : PTm 2) (v u : PTm n) {X Y Z : PTm 2}
    {N x y z D F E a b c : PTm n}
    (test : Γ ⊢[PRAAx] comparison X Y Z N x y z D F E a b c) :
    Γ ⊢[PRAAx] le (a*(F*E*portion X f h N x v u))
      (b*(D*E*portion Y f h N y v u)+c*(D*F*portion Z f h N z v u)) := by
  unfold portion total
  ipra_sum_lin on N [hi]
  ipra_rw [restrict_at (restrict X f) h _ _ _,restrict_at (restrict Y f) h _ _ _,
    restrict_at (restrict Z f) h _ _ _,restrict_at X f _ _ _,restrict_at Y f _ _ _,restrict_at Z f _ _ _]
  have row := test.allOpen.wk.impE hi
  apply le_congr _ _ (mul_le_mul_left
    (inst2 h (var 0) (Syn.shift u)*inst2 f (var 0) (Syn.shift v)) row) <;> unfold Syn.shift <;> ipra_ring

#print axioms compare_portions

end LeanProofs.IPRA.Combinatorics.WeightedTests
