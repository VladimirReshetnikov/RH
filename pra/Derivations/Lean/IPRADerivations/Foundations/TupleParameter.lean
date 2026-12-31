import IPRADerivations.Core.ProdLemmas
import IPRADerivations.Core.SpecializeTactic
import IPRADerivations.Foundations.FamilyParameter
import IPRADerivations.Foundations.TerminalLiftTuple

/-! # Changing the input of a mixed-radix tuple

Recovering the original parameter preserves the count and all digits,
including those outside the chosen tuple length. -/

set_option autoImplicit false
set_option maxHeartbeats 950000

namespace LeanProofs.IPRA.Foundations.FamilyComposition

open_ipra
open LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalLiftTuple (count digit edge small)

variable {n : ℕ} {Γ : List (Fm PTm n)} (r : PTm 2) (y : PTm 1) {x z : PTm n}

theorem count_at_point (k : PTm n) (h : Γ ⊢[PRAAx] inst1 y x ≐ z) :
    Γ ⊢[PRAAx] count (atPoint r y) x k ≐ count r z k := by
  apply prod_congr_bounded
  ipra_enter [hj] with [h] using [subst_inst1]
  exact at_point_eq _ _ _ h

theorem digit_at_point (p j : PTm n) (h : Γ ⊢[PRAAx] inst1 y x ≐ z) :
    Γ ⊢[PRAAx] digit (atPoint r y) x p j ≐ digit r z p j := by
  unfold digit
  ipra_rw [count_at_point r y j h,at_point_eq r y j h]

theorem edge_at_point (p j : PTm n) (h : Γ ⊢[PRAAx] inst1 y x ≐ z) :
    Γ ⊢[PRAAx] edge (atPoint r y) x p j ≐ edge r z p j :=
  congrPairT (.eqRefl _) (congrPairT (digit_at_point _ _ _ _ h) (digit_at_point _ _ _ _ h))

theorem small_at_point {k S : PTm n} (h : Γ ⊢[PRAAx] inst1 y x ≐ z)
    (u : Γ ⊢[PRAAx] small r z k S) :
    Γ ⊢[PRAAx] small (atPoint r y) x k S := by
  unfold small
  ipra_enter [hj] with [h,u] using [subst_inst1]
  ipra_specialize u at (var 0) as a with [hj] using [small]
  exact le_congr (at_point_eq _ _ _ h).eqSymm (.eqRefl _) a

#print axioms count_at_point
#print axioms digit_at_point
#print axioms edge_at_point
#print axioms small_at_point

end LeanProofs.IPRA.Foundations.FamilyComposition
