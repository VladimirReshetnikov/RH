import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.AdditiveCancellation
import IPRADerivations.Foundations.DivisionBounds

/-! # Cyclic translation to the last index -/

set_option autoImplicit false
set_option maxRecDepth 12000
set_option maxHeartbeats 1200000

namespace LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic

open_ipra
open LeanProofs.IPRA.Foundations.DivisionBounds (rem_lt)

variable {m : ℕ} {Γ : List (Fm PTm m)} {n i k : PTm m}

/-- Rotate a length-n row so i goes to the last position. -/
def toLast (n i k : PTm m) := rem (k + monus n (succ i)) n

ipra_subst toLast

theorem toLast_lt (i k : PTm m) (hn : Γ ⊢[PRAAx] le one n) :
    Γ ⊢[PRAAx] lt (toLast n i k) n :=
  rem_lt _ _ hn

theorem toLast_self (hn : Γ ⊢[PRAAx] le one n) (hi : Γ ⊢[PRAAx] lt i n) :
    Γ ⊢[PRAAx] toLast n i i ≐ pred n := by
  have pos := Common.pos_of_one_le hn
  have e := (congrPred ((eq_add_of_le hi).eqTrans (succ_add _ _))).eqTrans (pred_succ _)
  exact (rem_of_eq e.eqSymm).eqTrans (Division.div_mod_of_lt pos (Common.pred_lt pos)).andE₂

theorem toLast_unique (hn : Γ ⊢[PRAAx] le one n) (hi : Γ ⊢[PRAAx] lt i n)
    (hk : Γ ⊢[PRAAx] lt k n) (eq : Γ ⊢[PRAAx] toLast n i k ≐ pred n) :
    Γ ⊢[PRAAx] k ≐ i :=
  rem_add_cancel_right (Common.pos_of_one_le hn) hk hi (eq.eqTrans (toLast_self hn hi).eqSymm)

#print axioms toLast_lt
#print axioms toLast_self
#print axioms toLast_unique

end LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic
