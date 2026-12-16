import IPRADerivations.Foundations.PowerTactics
import IPRADerivations.Core.LogicTactics

/-! # Removing a scale from a power bound

Replace an empty fiber count by one. This keeps its power below any
positive upper bound, so the same argument covers empty and nonempty
fibers for every positive exponent. -/

set_option autoImplicit false

namespace LeanProofs.IPRA.Combinatorics.WeightedTests.Fibers

open_ipra

variable {n : ℕ} {Γ : List (Fm PTm n)}
variable {S T k A B : PTm n}

def positive (S : PTm n) := S + eqb S zero

ipra_subst positive

theorem le_positive (S : PTm n) : Γ ⊢[PRAAx] le S (positive S) :=
  le_add_right _ _

private theorem positive_empty (e : Γ ⊢[PRAAx] S ≐ zero) :
    Γ ⊢[PRAAx] positive S ≐ one :=
  (congrAdd e (eqb_of_eq e)).eqTrans (zero_add _)

theorem one_le_positive (S : PTm n) : Γ ⊢[PRAAx] le one (positive S) := by
  ipra_rcases eq_or_ne S zero as e | ne
  · exact le_congr (.eqRefl _) (positive_empty e).eqSymm (le_refl _)
  exact le_trans (OrderTactics.one_le_of_ne_zero ne) (le_positive _)

theorem positive_le (h : Γ ⊢[PRAAx] le one T) (e : Γ ⊢[PRAAx] le (pw S k) T) :
    Γ ⊢[PRAAx] le (pw (positive S) k) T := by
  ipra_rcases eq_or_ne S zero as z | ne with [h,e]
  · exact le_congr (PowerTactics.pt_pw_base_one (positive_empty z)).eqSymm (.eqRefl _) h
  have p : neg (S ≐ zero) :: Γ ⊢[PRAAx] positive S ≐ S :=
    (congrAdd (.eqRefl _) (eqb_of_ne ne)).eqTrans (add_zero _)
  exact le_congr (PowerTactics.pt_congr_pw p.eqSymm (.eqRefl _)) (.eqRefl _) e

theorem remove_scale (hk : Γ ⊢[PRAAx] le one k) (ht : Γ ⊢[PRAAx] le one T)
    (mass : Γ ⊢[PRAAx] le (pw S k) T)
    (weight : Γ ⊢[PRAAx] le (T * pw A k) (pw B k)) :
    Γ ⊢[PRAAx] le (positive S * A) B := by
  apply PowerTactics.pt_le_of_pw_le_pw hk
  exact le_congr (pw_mul_bases _ _ _).eqSymm (.eqRefl _)
    (le_trans (mul_le_mul_right _ (positive_le ht mass)) weight)

#print axioms one_le_positive
#print axioms le_positive
#print axioms remove_scale

end LeanProofs.IPRA.Combinatorics.WeightedTests.Fibers
