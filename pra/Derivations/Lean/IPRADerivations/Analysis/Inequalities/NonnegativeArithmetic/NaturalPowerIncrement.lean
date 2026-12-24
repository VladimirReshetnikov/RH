import IPRADerivations.Geometry.HypercubeSplit

/-! # Upper bound for one step of a natural power

Bernoulli's inequality at base p gives the desired estimate after
multiplication by p+1. -/

set_option autoImplicit false

namespace LeanProofs.IPRA.Analysis

open_ipra
open LeanProofs.IPRA.Geometry.HypercubeSplit (bernoulli)

theorem power_increment {n : ℕ} {Γ : List (Fm PTm n)} {d : PTm n} (p : PTm n)
    (hd : Γ ⊢[PRAAx] le one d) :
    Γ ⊢[PRAAx] le (pw (succ p) d) (pw p d + d * pw (succ p) (pred d)) := by
  have split : Γ ⊢[PRAAx] pw (succ p) d ≐ pw (succ p) (pred d) * succ p :=
    (congrAp2 powF (Common.pos_of_one_le hd) (.eqRefl _)).eqTrans (pw_succ _ _)
  apply Common.mul_cancel_le (Common.one_le_succ p)
  refine le_congr ((pw_succ _ _).eqTrans (mul_comm _ _)) ?_ (bernoulli p d)
  exact (congrAdd (.eqRefl _) (congrMul (.eqRefl _) split)).eqTrans (by ipra_ring)

#print axioms power_increment

end LeanProofs.IPRA.Analysis
