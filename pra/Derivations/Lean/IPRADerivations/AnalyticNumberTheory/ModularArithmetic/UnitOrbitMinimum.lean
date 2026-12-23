import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.UnitOrbitScore
import IPRADerivations.Core.OffsetOrder

/-! # Selecting a least eligible member of a unit orbit

Zero priorities are preferred. Any witness at a bounded power makes
the chosen site eligible and bounds its index from above. -/

set_option autoImplicit false

namespace LeanProofs.IPRA.AnalyticNumberTheory.ReducedResidues.UnitOrbit

open_ipra
open LeanProofs.IPRA.Order (eq_zero_of_lt_one lt_of_mul_lt_mul_left)
open Totient (phi)

variable {n : ℕ} {Γ : List (Fm PTm n)}

theorem least_zero (f : PTm 2) (x : PTm n) {D a s i : PTm n}
    (hD : Γ ⊢[PRAAx] le one D) (cop : Γ ⊢[PRAAx] gcd a D ≐ one)
    (hs : Γ ⊢[PRAAx] lt s (phi D)) (hi : Γ ⊢[PRAAx] le i (phi D))
    (good : Γ ⊢[PRAAx] inst2 f (site D a s i) x ≐ zero) :
    let t := rep f D a x s
    Γ ⊢[PRAAx] inst2 f t x ≐ zero ⋏ le t (site D a s i) := by
  intro t
  let v := site D a s i
  let fee := phi D * inst2 f t x
  have winner := (rep_spec f x hD cop hs).andE₂.andE₂.andE₂
  have free : Γ ⊢[PRAAx] cost f D x v ≐ v :=
    (congrAdd (.eqRefl _) (mul_eq_zero_of_right good)).eqTrans (add_zero _)
  have bound : Γ ⊢[PRAAx] le (t+fee) v :=
    le_congr winner.eqSymm free (best_le f D a x s i hi)
  have h := lt_of_le_of_lt (le_trans (le_add_left fee t) bound) (site_lt i hD cop hs)
  exact .andI (eq_zero_of_lt_one (lt_of_mul_lt_mul_left
    (lt_congr (.eqRefl _) (Common.mul_one_right _).eqSymm h))) (le_trans (le_add_right _ _) bound)

#print axioms least_zero

end LeanProofs.IPRA.AnalyticNumberTheory.ReducedResidues.UnitOrbit
